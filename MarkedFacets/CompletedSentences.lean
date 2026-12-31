/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.PairsWithFirst
public import MarkedFacets.CompactFamilies

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(`two_points_homotopy_type`) Let r(x, y) = (y - x)/|y - x| and ι(w) = (0, w). For 0 ≤ t ≤ 1 the points t x and t x + (t + (1 - t)/|y - x|)(y - x) are different, because the factor of y - x is positive. At t = 0 they are the pair ι(r(x, y)), at t = 1 the
pair (x, y). So ι ∘ r is homotopic to the identity. And r(ι(w)) = (w - 0)/|w| = w, because |w| = 1. So r ∘ ι is the identity of S², and in particular homotopic to it.
(`pair_frame_homotopic`) Let M_k be the four vectors of the facet F_k, for the forms ℓ and the corners of the whole system, and M_k = M_1 A_k. Then M_j = M_i (A_i⁻¹ A_j). So A_i⁻¹ A_j is the matrix of the pair (F_i, F_j) for the following choice: the forms ℓ_i, ℓ_j,
σ the sum of all forms, c_i and c_j the means, p the mean of all points c_k. This choice is admitted for the pair (Step 8.b): the conditions on it are some of the conditions for the whole system. The second choice is that of the definition of the frame map M of the
pair: its forms ℓ'_i and ℓ'_j, σ' = ℓ'_i + ℓ'_j, the means, and p the middle of the two means. Here c_j - p = -(c_i - p), so the matrix is (-1) ⊕ M, and γ((-1) ⊕ M) = M, because τ is the identity for the direction -e₁. The two choices have the same corners.
They are joined by three moves (`choices_hom`). The forms ℓ' are positive multiples of ℓ, so both choices are admitted with the forms ℓ. (1) Move c_i, c_j, p along segments to the means for σ. (2) Move σ along the segment to σ', with the means at each time. (3) Move the points along
segments to those of the second choice. At each time the choice is admitted, so the matrix B of the pair is defined, continuous in (t, y), invertible, and its first column has not the direction e₁. So γ(B) is defined, continuous and invertible: a homotopy in GL₃(ℝ) from M to
γ(A_i⁻¹ A_j). For i = 1 we have A_1 = 1, and M is homotopic to γ(A_j) (`first_pair_frame_homotopic`).
Other corners (`corners_hom`, `pair_frame_any_choice`): the new corner frame of F_n is the old one times a matrix P_n(y), and P_n is joined to a constant N_n by a continuous family R_n of invertible matrices (Step 8.b, change of the corners). The new frame map is P_i⁻¹ M P_j, and
R_i⁻¹ M R_j joins N_i⁻¹ M N_j to it.
(`contractible_realized`, a supplement) Let H be a homotopy from a constant map S → S with the value y₀ to the identity of S. For a map f from S the family f ∘ H joins the constant f(y₀) to f. Apply this to the joint frame map: A_j(H(t, y)) is in 𝒲_m at each time, because each A(y) is. So the
joint frame map is homotopic to one constant, for each choice. By the statement (∗) the family has an extension, and by Theorem G (a) it is realized.

=== FIDELITY
Printed (the remark after Example 8.4, last sentence): "The space of two different points of ℝ³ has the homotopy type of S², and π₂(GL₃(ℝ))=0."
Lean: `two_points_homotopy_type`. `P3` is the space of the pairs (x, y) of points of ℝ³ with x ≠ y, `sphere` the set u₀² + u₁² + u₂² = 1 in ℝ³, both with the topology of a subspace. The two maps are given by their formulas, and both composites are homotopic to the identity.
`two_points_homotopy_equiv` says the same with the homotopy equivalences of Mathlib. The second half of the sentence is `sphere_gl_null` of `PairsWithFirst.lean`.
Printed (the same remark): "With F_i as reference facet the frame map of the pair (F_i,F_j) is homotopic to γ(A_i⁻¹A_j), by the comparison after (8.2), with F_i in place of F_1."
Lean: `pair_frame_homotopic`. S is any topological space, F a continuous family of systems of m ≥ 2 facets with fixed face lists. `IsJointFrameMapFor F l a b c d j0 A`: A is the joint frame map of Section 8.2 for the continuous forms l, the corners (a; b, c, d) and the first facet
j0; `IsPairFrameMapFor`: M is the frame map of the pair for the forms l'. These are the formulas of `IsJointFrameMap` and `IsPairFrameMap` in `Challenge.lean`, with the choice named (`joint_for`, `pair_for`). In both definitions the corners are chosen, one for each facet; the
theorem has the same corners of F_i and F_j in both maps, and any continuous forms l' for the pair. `HomotopicInGL3 M M'`: M and M' are continuous maps S → GL₃(ℝ), joined by a homotopy in GL₃(ℝ). i ≠ j are any two facets, also the first one. `gam` is γ. `pair_frame_exists`: such a map M exists.
The print does not speak of a change of the corners at this place. For it, `pair_frame_any_choice` gives a homotopy up to constant invertible factors N⁻¹ and N'. That these factors can be needed (the exchange of the two outer vertices of one corner changes the sign of the
determinant) is a remark here, not a theorem of this file.
Printed (Section 8.2, two facets): "So γ(A_j) is homotopic to M_{1j}." Lean: `first_pair_frame_homotopic`, with the same corners in both maps. Any facet can be the first one.
Supplements that the paper does not print: `contractible_realized`. S is a compact contractible basic set; it is not empty because it is contractible. The first part: for each topological space Y and each continuous f : S → Y there is a point c of Y such that f is homotopic to the constant map c
(`maps_from_contractible`: also for S any contractible space). The second part, for each regular family F of systems of at least two facets on S: each joint frame map (any first facet, any continuous choice of the forms, any corners) is homotopic to one constant, F has an extension, and F
is realized (`IsRealized` of `Challenge.lean`). `joint_null_contractible` is the statement on the frame map for a continuous family over any contractible space, and `star_contractible` of `CompactFamilies.lean` the extension for a continuous family over a compact contractible Hausdorff space.
Other statements without a printed counterpart: `corners_hom`, `pair_frame_any_choice` and `choices_hom`. The last one is only a part of Step 8.b, which is `choices_continuous` and `choices_semialgebraic` in `Statements.lean`.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `two_points_homotopy_equiv` SAME and `two_points_homotopy_type` STRONGER, because it names the two maps. `pair_frame_homotopic` STRONGER: also if one of the two is the first
facet, and for any continuous forms of the pair. `pair_frame_exists` WEAKER: alone it gives only the matrix M; that M is continuous and invertible, and the homotopy, are in `pair_frame_homotopic`. `first_pair_frame_homotopic` SAME.
`choices_hom` WEAKER than Step 8.b: the directions, the change of the corners, the semialgebraic case and the linear bijections are missing. `corners_hom` and `pair_frame_any_choice` match no printed sentence.

Reader, against the printed text: `first_pair_frame_homotopic` SAME. `maps_from_contractible`, `joint_null_contractible` DIFFERENT: the paper has no such passage.
-/

open Module Matrix Topology unitInterval

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples MarkedFacets.Rotations MarkedFacets.Definitions
open PL.M5 PT4.Dm PT4.Jc PT4.Jl PT4.Jf PT4.Mf
open PT4.Jk (bc)

/-! ## The space of two different points of `ℝ³` -/

/-- **The space of two different points of `ℝ³` has the homotopy type of `S²`.** There are continuous maps `r`, from the pairs to `S²`, and `ι`, from `S²` to the pairs, namely `r (x, y) = (y - x)/|y - x|` and `ι w = (0, w)`, such that `ι ∘ r` is homotopic
to the identity of the space of pairs and `r ∘ ι` is homotopic to the identity of `S²`. -/
theorem two_points_homotopy_type : ∃ (r : C(P3, sphere)) (ι : C(sphere, P3)), (∀ p : P3, (r p).1 = (√(Remarks.nn (p.1.2 - p.1.1)))⁻¹ • (p.1.2 - p.1.1)) ∧ (∀ w : sphere, (ι w).1 = (0, w.1)) ∧
    (ι.comp r).Homotopic (ContinuousMap.id P3) ∧ (r.comp ι).Homotopic (ContinuousMap.id sphere) := by
  have ne : ∀ p : P3, p.1.2 - p.1.1 ≠ 0 := fun p => sub_ne_zero.2 (Ne.symm p.2)
  have c1 : Continuous fun p : P3 => p.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun p : P3 => p.1.2 := continuous_snd.comp continuous_subtype_val
  let ρ : P3 → ℝ := fun p => √(Remarks.nn (p.1.2 - p.1.1))
  have ρ0 : ∀ p, 0 < ρ p := fun p => Real.sqrt_pos.2 (nn_pos (ne p))
  have cn : Continuous Remarks.nn := by unfold Remarks.nn; fun_prop
  have cρ : Continuous ρ := Real.continuous_sqrt.comp (cn.comp (c2.sub c1))
  have cv : Continuous fun p : P3 => (ρ p)⁻¹ • (p.1.2 - p.1.1) := (cρ.inv₀ fun p => (ρ0 p).ne').smul (c2.sub c1)
  let r : C(P3, sphere) := ⟨fun p => ⟨(ρ p)⁻¹ • (p.1.2 - p.1.1), by
    have q : ρ p ^ 2 = Remarks.nn (p.1.2 - p.1.1) := Real.sq_sqrt (nn_nonneg _)
    show ((ρ p)⁻¹ * _) ^ 2 + ((ρ p)⁻¹ * _) ^ 2 + ((ρ p)⁻¹ * _) ^ 2 = 1
    have : (ρ p)⁻¹ ^ 2 * Remarks.nn (p.1.2 - p.1.1) = 1 := by rw [← q, ← mul_pow, inv_mul_cancel₀ (ρ0 p).ne', one_pow]
    unfold Remarks.nn at this
    linear_combination this⟩, (by refine Continuous.subtype_mk ?_ _; exact cv)⟩
  let ι : C(sphere, P3) := ⟨fun w => ⟨(0, w.1), fun h => by
    have h' : (0 : Fin 3 → ℝ) = w.1 := h
    have := w.2; rw [← h'] at this
    have : (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := this
    norm_num at this⟩, (by refine Continuous.subtype_mk ?_ _; exact (continuous_const.prodMk continuous_subtype_val))⟩
  have t0 : ∀ x : I × P3, 0 < (x.1 : ℝ) + (1 - x.1) * (ρ x.2)⁻¹ := fun x => by
    have h1 := x.1.2.1; have h2 := x.1.2.2; have h3 := inv_pos.2 (ρ0 x.2)
    rcases h1.eq_or_lt with q | q
    · rw [← q]; simpa using h3
    · have := mul_nonneg (sub_nonneg.2 h2) h3.le; linarith
  have s : Continuous fun x : I × P3 => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨r, ι, fun _ => rfl, fun _ => rfl, ⟨⟨⟨fun x => ⟨((x.1 : ℝ) • x.2.1.1, (x.1 : ℝ) • x.2.1.1 + ((x.1 : ℝ) + (1 - x.1) * (ρ x.2)⁻¹) • (x.2.1.2 - x.2.1.1)), fun h => ?_⟩, ?_⟩, fun p => ?_, fun p => ?_⟩⟩, ?_⟩
  · have h' : (x.1 : ℝ) • x.2.1.1 = (x.1 : ℝ) • x.2.1.1 + ((x.1 : ℝ) + (1 - x.1) * (ρ x.2)⁻¹) • (x.2.1.2 - x.2.1.1) := h
    exact smul_ne_zero (t0 x).ne' (ne x.2) (left_eq_add.1 h')
  · have a : Continuous fun x : I × P3 => (x.1 : ℝ) • x.2.1.1 := s.smul (c1.comp continuous_snd)
    exact (by refine Continuous.subtype_mk ?_ _; exact (a.prodMk (a.add ((s.add ((continuous_const.sub s).mul ((cρ.comp continuous_snd).inv₀ fun x => (ρ0 _).ne'))).smul ((c2.sub c1).comp continuous_snd)))))
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((0 : I) : ℝ) • p.1.1 = 0; simp
    · show ((0 : I) : ℝ) • p.1.1 + (((0 : I) : ℝ) + (1 - ((0 : I) : ℝ)) * (ρ p)⁻¹) • (p.1.2 - p.1.1) = (ρ p)⁻¹ • (p.1.2 - p.1.1); simp
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((1 : I) : ℝ) • p.1.1 = p.1.1; simp
    · show ((1 : I) : ℝ) • p.1.1 + (((1 : I) : ℝ) + (1 - ((1 : I) : ℝ)) * (ρ p)⁻¹) • (p.1.2 - p.1.1) = p.1.2; simp
  · have e : r.comp ι = ContinuousMap.id sphere := ContinuousMap.ext fun w => Subtype.ext (by
      show (√(Remarks.nn (w.1 - 0)))⁻¹ • (w.1 - 0) = w.1
      have : Remarks.nn w.1 = 1 := w.2
      rw [sub_zero, this, Real.sqrt_one, inv_one, one_smul])
    rw [e]

/-- the same as a homotopy equivalence of Mathlib -/
theorem two_points_homotopy_equiv : Nonempty (ContinuousMap.HomotopyEquiv P3 sphere) := by
  obtain ⟨r, ι, -, -, h1, h2⟩ := two_points_homotopy_type
  exact ⟨⟨r, ι, h1, h2⟩⟩

/-! ## Homotopic maps to `GL₃(ℝ)` -/

section hom
variable {S : Type} [TopologicalSpace S]

/-- `M` and `M'` are continuous maps `S → GL₃(ℝ)`, and they are homotopic as such maps. -/
def HomotopicInGL3 (M M' : S → M3) : Prop := ∃ f g : C(S, G3), (∀ y, (f y).1 = M y) ∧ (∀ y, (g y).1 = M' y) ∧ f.Homotopic g

theorem HomotopicInGL3.symm {M M' : S → M3} (h : HomotopicInGL3 M M') : HomotopicInGL3 M' M := by
  obtain ⟨f, g, a, b, c⟩ := h; exact ⟨g, f, b, a, c.symm⟩

theorem HomotopicInGL3.trans {M M' M'' : S → M3} (h : HomotopicInGL3 M M') (h' : HomotopicInGL3 M' M'') : HomotopicInGL3 M M'' := by
  obtain ⟨f, g, a, b, c⟩ := h
  obtain ⟨f', g', a', b', c'⟩ := h'
  have e : g = f' := ContinuousMap.ext fun y => Subtype.ext ((b y).trans (a' y).symm)
  exact ⟨f, g', a, b', c.trans (e ▸ c')⟩

/-- a continuous family of invertible matrices over `[0,1] × S` is a homotopy -/
theorem hom_of {M M' : S → M3} (H : I × S → M3) (c : Continuous H) (d : ∀ x, (H x).det ≠ 0) (h0 : ∀ y, H (0, y) = M y) (h1 : ∀ y, H (1, y) = M' y) : HomotopicInGL3 M M' := by
  have k : ∀ t : I, Continuous fun y : S => H (t, y) := fun t => c.comp (Continuous.prodMk_right t)
  refine ⟨⟨fun y => ⟨H (0, y), d _⟩, ?_⟩, ⟨fun y => ⟨H (1, y), d _⟩, ?_⟩, h0, h1, ⟨⟨⟨fun x => ⟨H x, d x⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩⟩⟩
  · refine Continuous.subtype_mk ?_ _; exact k 0
  · refine Continuous.subtype_mk ?_ _; exact k 1
  · refine Continuous.subtype_mk ?_ _; exact c

/-! ## The moves of Step 8.b as homotopies -/

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} {j0 : J} {A A' : J → S → M4}

/-- a continuous family of admitted choices over `[0,1] × S` that joins `D0` and `D1` joins the maps `γ(A_j)` -/
theorem fam_hom (gc : ∀ j v i, Continuous fun y => g y j v i) (K : ∀ y j, Fac3 (L j) (g y j)) {E : Dat (I × S) J V} (h : IsCh (Cts (I × S)) L (fun z => g z.2) E) {D0 D1 : Dat S J V} (c0 : IsCh (Cts S) L g D0) (c1 : IsCh (Cts S) L g D1)
    (e0 : ∀ y, E.M (fun z => g z.2) (0, y) = D0.M g y) (e1 : ∀ y, E.M (fun z => g z.2) (1, y) = D1.M g y) (a : IsOm D0 g j0 A) (a' : IsOm D1 g j0 A') {j : J} (hj : j ≠ j0) :
    HomotopicInGL3 (fun y => gam (A j y)) fun y => gam (A' j y) := by
  have gG : ∀ j v i, Continuous fun z : I × S => g z.2 j v i := fun j v i => (gc j v i).comp continuous_snd
  have KG : ∀ (z : I × S) j, Fac3 (L j) (g z.2 j) := fun z => K z.2
  obtain ⟨H, h1, h2⟩ := om_ex (PT4.Jl.cont_cls (I × S)) (g := fun z : I × S => g z.2) gG KG h j0
  have w := om_W (g := fun z : I × S => g z.2) KG h h1
  have p0 : IsOm D0 g j0 fun j y => H j (0, y) := fun y j n => by
    have := h1 (0, y) j n
    rw [e0] at this; exact this
  have p1 : IsOm D1 g j0 fun j y => H j (1, y) := fun y j n => by
    have := h1 (1, y) j n
    rw [e1] at this; exact this
  have q0 := om_uniq K c0 p0 a
  have q1 := om_uniq K c1 p1 a'
  have G : ∀ z, Good (H j z) := fun z => ⟨(w z).2.1 j, ((dir_W (B := fun j => H j z) (w z).1 (w z).2.1 (w z).2.2).1 j hj).2⟩
  refine hom_of (fun z => gam (H j z)) (gam_cont (continuous_matrix (h2 j)) G) (fun z => gam_ne (G z)) (fun y => ?_) fun y => ?_
  · show gam (H j (0, y)) = _; rw [show H j (0, y) = A j y from congrFun (congrFun q0 j) y]
  · show gam (H j (1, y)) = _; rw [show H j (1, y) = A' j y from congrFun (congrFun q1 j) y]

/-- a segment of continuous functions -/
theorem seg_cts {u v : S → ℝ} (hu : Continuous u) (hv : Continuous v) : Continuous fun z : I × S => (1 - (z.1 : ℝ)) * u z.2 + z.1 * v z.2 := by
  have s : Continuous fun z : I × S => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub s).mul (hu.comp continuous_snd)).add (s.mul (hv.comp continuous_snd))

/-- other points `c_j` and `p`, for the same forms -/
theorem pts_hom (gc : ∀ j v i, Continuous fun y => g y j v i) (K : ∀ y j, Fac3 (L j) (g y j)) {D : Dat S J V} {c2 : J → S → EV 5} {p2 : S → EV 5} (h : IsCh (Cts S) L g D) (h' : IsCh (Cts S) L g { D with c := c2, p := p2 })
    (a : IsOm D g j0 A) (a' : IsOm { D with c := c2, p := p2 } g j0 A') {j : J} (hj : j ≠ j0) : HomotopicInGL3 (fun y => gam (A j y)) fun y => gam (A' j y) := by
  have up : ∀ {f : S → ℝ}, Continuous f → Continuous fun z : I × S => f z.2 := fun h => h.comp continuous_snd
  refine fam_hom gc K (E := ⟨fun j z => D.l j z.2, fun z => D.ρ z.2, fun j z => (1 - (z.1 : ℝ)) • D.c j z.2 + (z.1 : ℝ) • c2 j z.2, fun z => (1 - (z.1 : ℝ)) • D.p z.2 + (z.1 : ℝ) • p2 z.2, D.a, D.b, D.c', D.d⟩)
    ⟨fun j i => up (h.lF j i), fun i => up (h.sF i), fun j i => seg_cts (h.cF j i) (h'.cF j i), fun i => seg_cts (h.pF i) (h'.pF i), fun z => (h.ch z.2).seg (h'.ch z.2) z.1.2.1 z.1.2.2, h.cor⟩ h h' (fun y => ?_) (fun y => ?_) a a' hj
  · funext j; simp only [Dat.M, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · funext j; simp only [Dat.M, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]

/-- another form `σ`, with the mean points -/
theorem sig_hom (J2 : 2 ≤ Fintype.card J) (gc : ∀ j v i, Continuous fun y => g y j v i) (K : ∀ y j, Fac3 (L j) (g y j)) {l : J → S → EV 5} {ρ ρ' : S → EV 5} (lF : ∀ j i, Continuous fun y => l j y i) (sF : ∀ i, Continuous fun y => ρ y i) (sF' : ∀ i, Continuous fun y => ρ' y i)
    (P : ∀ y, PosM (g y) fun j => l j y) (s : ∀ y j v, 0 < ρ y ⬝ᵥ g y j v) (s' : ∀ y j v, 0 < ρ' y ⬝ᵥ g y j v) {a b c' d : ∀ j, V j} (C : ∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B')
    (o : IsOm ⟨l, ρ, fun j y => cs (ρ y) (g y) j, fun y => ps (ρ y) (g y), a, b, c', d⟩ g j0 A) (o' : IsOm ⟨l, ρ', fun j y => cs (ρ' y) (g y) j, fun y => ps (ρ' y) (g y), a, b, c', d⟩ g j0 A') {j : J} (hj : j ≠ j0) :
    HomotopicInGL3 (fun y => gam (A j y)) fun y => gam (A' j y) := by
  have hF := PT4.Jl.cont_cls S
  let τ : I × S → EV 5 := fun z => (1 - (z.1 : ℝ)) • ρ z.2 + (z.1 : ℝ) • ρ' z.2
  have τF : ∀ i, Continuous fun z => τ z i := fun i => seg_cts (sF i) (sF' i)
  have τ0 : ∀ z j v, 0 < τ z ⬝ᵥ g z.2 j v := fun z j v => by
    show 0 < ((1 - (z.1 : ℝ)) • ρ z.2 + (z.1 : ℝ) • ρ' z.2) ⬝ᵥ g z.2 j v
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 := s z.2 j v; have h2 := s' z.2 j v
    rcases z.1.2.1.eq_or_lt with h | h
    · rw [← h]; simpa using h1
    · have := mul_pos h h2; have := mul_nonneg (sub_nonneg.2 z.1.2.2) h1.le; linarith
  refine fam_hom gc K (E := ⟨fun j z => l j z.2, τ, fun j z => cs (τ z) (g z.2) j, fun z => ps (τ z) (g z.2), a, b, c', d⟩) (isCh_std (PT4.Jl.cont_cls (I × S)) J2 (g := fun z : I × S => g z.2) (fun j v i => (gc j v i).comp continuous_snd) (fun z => K z.2) (fun j i => (lF j i).comp continuous_snd) τF (fun z => P z.2) τ0 C)
    (isCh_std hF J2 gc K lF sF P s C) (isCh_std hF J2 gc K lF sF' P s' C) (fun y => ?_) (fun y => ?_) o o' hj
  · have e : τ (0, y) = ρ y := by simp [τ]
    funext j; simp only [Dat.M, e]
  · have e : τ (1, y) = ρ' y := by simp [τ]
    funext j; simp only [Dat.M, e]

/-- **Step 8.b as a homotopy.** Two admitted choices of the forms `ℓ_j`, of `σ`, of the points `c_j` and of `p`, with the same corners, give homotopic maps `γ(A_j)`. -/
theorem choices_hom (J2 : 2 ≤ Fintype.card J) (gc : ∀ j v i, Continuous fun y => g y j v i) (K : ∀ y j, Fac3 (L j) (g y j)) {l l2 : J → S → EV 5} {ρ ρ2 p p2 : S → EV 5} {c c2 : J → S → EV 5} {a b c' d : ∀ j, V j}
    (h : IsCh (Cts S) L g ⟨l, ρ, c, p, a, b, c', d⟩) (h' : IsCh (Cts S) L g ⟨l2, ρ2, c2, p2, a, b, c', d⟩) (o : IsOm ⟨l, ρ, c, p, a, b, c', d⟩ g j0 A) (o' : IsOm ⟨l2, ρ2, c2, p2, a, b, c', d⟩ g j0 A') {j : J} (hj : j ≠ j0) :
    HomotopicInGL3 (fun y => gam (A j y)) fun y => gam (A' j y) := by
  have hF := PT4.Jl.cont_cls S
  have P : ∀ y, PosM (g y) fun j => l j y := fun y => (h.ch y).pos
  have s1 : ∀ y j v, 0 < ρ y ⬝ᵥ g y j v := fun y => (h.ch y).sg
  have s2 : ∀ y j v, 0 < ρ2 y ⬝ᵥ g y j v := fun y => (h'.ch y).sg
  have h3 : IsCh (Cts S) L g ⟨l, ρ2, c2, p2, a, b, c', d⟩ := ⟨h.lF, h'.sF, h'.cF, h'.pF, fun y => (h'.ch y).forms J2 (K y) (P y), h.cor⟩
  have t1 := isCh_std hF J2 gc K h.lF h.sF P s1 h.cor
  have t2 := isCh_std hF J2 gc K h.lF h'.sF P s2 h.cor
  obtain ⟨A1, o1, -⟩ := om_ex hF gc K t1 j0
  obtain ⟨A2, o2, -⟩ := om_ex hF gc K t2 j0
  have n1 := pts_hom gc K h t1 o o1 hj
  have n2 := sig_hom J2 gc K h.lF h.sF h'.sF P s1 s2 h.cor o1 o2 hj
  have n3 := pts_hom gc K t2 h3 o2 (A' := A') o' hj
  exact n1.trans (n2.trans n3)
end hom

/-! ## The frame map of a pair -/

section pairs
variable {S J : Type} [TopologicalSpace S] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5}

/-- `A` is the joint frame map of `F` with the first facet `j0`, for the forms `l` and the corners `(a; b, c, d)`. -/
def IsJointFrameMapFor (F : S → ∀ j, V j → Fin 5 → ℝ) (l : J → S → Fin 5 → ℝ) (a b c d : ∀ j, V j) (j0 : J) (A : J → S → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ y j n, frame (fun j => l j y) (F y) a b c d j n = ∑ i, A j y i n • frame (fun j => l j y) (F y) a b c d j0 i

/-- `M` is the frame map of a pair of facets, for the forms `l` and the corners `(a; b, c, d)`. -/
def IsPairFrameMapFor {V : Fin 2 → Type} (F : S → ∀ j, V j → Fin 5 → ℝ) (l : Fin 2 → S → Fin 5 → ℝ) (a b c d : ∀ j, V j) (M : S → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ y j, cornerFrame (∑ i, l i y) (F y 1) (a 1) (b 1) (c 1) (d 1) j = ∑ i, M y i j • cornerFrame (∑ i, l i y) (F y 0) (a 0) (b 0) (c 0) (d 0) i

omit [TopologicalSpace S] in
/-- `IsJointFrameMap` of `Challenge.lean` is `IsJointFrameMapFor` for some choice -/
theorem joint_for {C : Set (S → ℝ)} {j0 : J} {A : J → S → M4} : IsJointFrameMap C L F j0 A ↔ ∃ l a b c d, IsChoice C L F l a b c d ∧ IsJointFrameMapFor F l a b c d j0 A := Iff.rfl

omit [TopologicalSpace S] in
/-- `IsPairFrameMap` of `Challenge.lean` is `IsPairFrameMapFor` for some choice -/
theorem pair_for {V : Fin 2 → Type} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → EV 5} {C : Set (S → ℝ)} {M : S → M3} : IsPairFrameMap C L F M ↔ ∃ l a b c d, IsChoice C L F l a b c d ∧ IsPairFrameMapFor F l a b c d M := Iff.rfl

omit [TopologicalSpace S] in
/-- the frame map of a pair as a joint frame map, for the same choice -/
theorem pair_std {W : Fin 2 → Type} [∀ n, Fintype (W n)] {g : S → ∀ n, W n → EV 5} {l : Fin 2 → S → EV 5} {a b c d : ∀ n, W n} {M : S → M3} (r : IsPairFrameMapFor g l a b c d M) :
    IsOm (stdD l g a b c d) g 0 (fun n y => if n = 0 then 1 else bl (M y)) ∧ ∀ y, gam (bl (M y)) = M y := by
  have ub : ∀ y, un (fcol (bl (M y))) = -e1 := fun y => by
    have : fcol (bl (M y)) = -e1 := by funext i; fin_cases i <;> simp [fcol, bl, e1]
    rw [this]
    have := un_smul (u := -e1) (by simp [e1, dotProduct, Fin.sum_univ_four]) one_pos
    rwa [one_smul] at this
  refine ⟨fun y n m => ?_, fun y => ?_⟩
  · fin_cases n
    · show _ = ∑ i, (1 : M4) i m • _
      rw [Finset.sum_eq_single m (fun i _ q => by rw [one_apply_ne q, zero_smul]) (fun q => absurd (Finset.mem_univ _) q), one_apply_eq, one_smul]; rfl
    · show (stdD l g a b c d).M g y 1 m = ∑ i, bl (M y) i m • (stdD l g a b c d).M g y 0 i
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun k => ?_) m
      · have e : ∀ i : Fin 3, bl (M y) i.succ 0 = 0 := fun i => by fin_cases i <;> rfl
        rw [Finset.sum_eq_zero fun i _ => by rw [e, zero_smul], add_zero]
        show ctr _ _ 1 - pM _ _ = (-1 : ℝ) • (ctr _ _ 0 - pM _ _)
        rw [neg_one_smul]; exact mean_two _ _
      · have e : bl (M y) 0 k.succ = 0 := by fin_cases k <;> rfl
        have e' : ∀ i : Fin 3, bl (M y) i.succ k.succ = M y i k := fun i => by fin_cases i <;> fin_cases k <;> rfl
        rw [e, zero_smul, zero_add]
        simp only [e']
        have q : (∑ i, l i y) = sgm fun j => l j y := rfl
        have := r y k
        rw [q] at this
        exact this
  · unfold gam; rw [ub]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PL.M5.cg, PL.M5.rot, bl, e1]

/-- **The frame map of the pair `(F_i, F_j)` is homotopic to `γ(A_i⁻¹ A_j)`.** Let `A` be the joint frame map of the whole system, with any first facet `j0`, for continuous forms `l` and the corners `(a; b, c, d)`. Let `M` be the frame map of the pair
`(F_i, F_j)`, `i ≠ j`, for any continuous forms `l'` of the pair and the same two corners. Then `M` and `y ↦ γ(A_i(y)⁻¹ A_j(y))` are homotopic maps `S → GL₃(ℝ)`. -/
theorem pair_frame_homotopic (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {l : J → S → EV 5} {a b c d : ∀ j, V j} (hc : IsChoice (ContinuousFunctions S) L F l a b c d) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMapFor F l a b c d j0 A)
    {i j : J} (ij : i ≠ j) {l' : Fin 2 → S → EV 5} (hc' : IsChoice (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) l' (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)))
    {M : S → M3} (hM : IsPairFrameMapFor (pairOf F i j) l' (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) M) :
    HomotopicInGL3 M fun y => gam ((A i y)⁻¹ * A j y) := by
  have cg : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  obtain ⟨h1', h2', h3'⟩ := choice_iff.1 hc'
  let D := stdD l F a b c d
  have hD : IsCh (Cts S) L F D := isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3
  have o : IsOm D F j0 A := hA
  have w := om_W K hD o
  have o' : IsOm D F i fun j y => (A i y)⁻¹ * A j y := rebase o i fun y => (w y).2.1 i
  have inj : ∀ {n m : Fin 2}, n ≠ m → (![i, j] n) ≠ ![i, j] m := fun {n m} h => by
    fin_cases n <;> fin_cases m <;> first | exact absurd rfl h | exact ij | exact ij.symm
  have hD2 : IsCh (Cts S) (listsOf L i j) (pairOf F i j) ⟨fun n => D.l (![i, j] n), D.ρ, fun n => D.c (![i, j] n), D.p, fun n => a (![i, j] n), fun n => b (![i, j] n), fun n => c (![i, j] n), fun n => d (![i, j] n)⟩ :=
    ⟨fun n => hD.lF _, hD.sF, fun n => hD.cF _, hD.pF, fun y => ⟨⟨fun n => (hD.ch y).pos.z _, fun n m h => (hD.ch y).pos.p _ _ (inj h)⟩, fun n => (hD.ch y).sg _, fun n => (hD.ch y).c1 _, (hD.ch y).p1, fun n => (hD.ch y).cz _,
      fun n m h => (hD.ch y).cp _ _ (inj h), fun n => (hD.ch y).pp _⟩, fun n => hD.cor _⟩
  have K2 : ∀ y n, Fac3 (listsOf L i j n) (pairOf F i j y n) := fun y n => K y _
  have cg2 : ∀ n v i', Continuous fun y => pairOf F i j y n v i' := fun n v i' => cg _ v i'
  have J22 : 2 ≤ Fintype.card (Fin 2) := by simp
  have hD1 := isCh_stdD (PT4.Jl.cont_cls S) J22 cg2 K2 h1' h2' h3'
  obtain ⟨o1, e1⟩ := pair_std hM
  have T := choices_hom J22 cg2 K2 hD1 hD2 o1 (A' := fun n y => (A i y)⁻¹ * A (![i, j] n) y) (fun y n m => o' y (![i, j] n) m) (j := 1) (by decide)
  have e : (fun y => gam (if (1 : Fin 2) = 0 then 1 else bl (M y))) = M := funext fun y => by rw [ite_eq_right (by decide)]; exact e1 y
  rw [e] at T
  exact T

/-- **The frame map of the pair `(F_1, F_j)` is homotopic to `γ(A_j)`**: the case in which `F_i` is the first facet of the joint frame map. -/
theorem first_pair_frame_homotopic (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {l : J → S → EV 5} {a b c d : ∀ j, V j} (hc : IsChoice (ContinuousFunctions S) L F l a b c d) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMapFor F l a b c d j0 A)
    {j : J} (h : j0 ≠ j) {l' : Fin 2 → S → EV 5} (hc' : IsChoice (ContinuousFunctions S) (listsOf L j0 j) (pairOf F j0 j) l' (fun n => a (![j0, j] n)) (fun n => b (![j0, j] n)) (fun n => c (![j0, j] n)) (fun n => d (![j0, j] n)))
    {M : S → M3} (hM : IsPairFrameMapFor (pairOf F j0 j) l' (fun n => a (![j0, j] n)) (fun n => b (![j0, j] n)) (fun n => c (![j0, j] n)) (fun n => d (![j0, j] n)) M) :
    HomotopicInGL3 M fun y => gam (A j y) := by
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have cg : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  have w := om_W K (isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3) (show IsOm (stdD l F a b c d) F j0 A from hA)
  have T := pair_frame_homotopic J2 cF hF hc hA h hc' hM
  rwa [show (fun y => gam ((A j0 y)⁻¹ * A j y)) = fun y => gam (A j y) from funext fun y => by rw [(w y).1, inv_one, Matrix.one_mul]] at T

omit [Fintype J] in
/-- for each continuous choice for a pair the frame map exists -/
theorem frame_for {W : Fin 2 → Type} [∀ n, Fintype (W n)] {L' : ∀ n, Set (Set (W n))} {g : S → ∀ n, W n → EV 5} (cg : ∀ n v i, Continuous fun y => g y n v i) (K : ∀ y n, Fac3 (L' n) (g y n)) {l : Fin 2 → S → EV 5} {a b c d : ∀ n, W n}
    (h : IsChoice (ContinuousFunctions S) L' g l a b c d) : ∃ M, IsPairFrameMapFor g l a b c d M := by
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 h
  obtain ⟨B0, B0', C0⟩ := h3 0
  obtain ⟨B1, B1', C1⟩ := h3 1
  obtain ⟨M, -, -, r⟩ := frm_rel (PT4.Jl.cont_cls S) (fun v i => cg 0 v i) (fun v i => cg 1 v i) (fun y => K y 0) (fun y => K y 1) (h1 1) (h1 0) (fun y => PL4J.pos2 (h2 y)) C0 C1
  refine ⟨M, fun y k => ?_⟩
  have q : (∑ n, l n y) = sgm fun n => l n y := rfl
  rw [q]
  have := r y k
  rw [← PL4J.frm1 (h2 y), ← PL4J.frm0 (h2 y)] at this
  exact this

omit [Fintype J] in
/-- The frame map `M` of the theorem exists, for the forms and the corners of the whole system: so the theorem is not empty. -/
theorem pair_frame_exists (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {l : J → S → EV 5} {a b c d : ∀ j, V j} (hc : IsChoice (ContinuousFunctions S) L F l a b c d) {i j : J} (ij : i ≠ j) :
    IsChoice (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) (fun n => l (![i, j] n)) (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) ∧
    ∃ M, IsPairFrameMapFor (pairOf F i j) (fun n => l (![i, j] n)) (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) M := by
  have inj : ∀ {n m : Fin 2}, n ≠ m → (![i, j] n) ≠ ![i, j] m := fun {n m} h => by
    fin_cases n <;> fin_cases m <;> first | exact absurd rfl h | exact ij | exact ij.symm
  have C : IsChoice (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) (fun n => l (![i, j] n)) (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) :=
    ⟨fun n => hc.1 _, fun y => ⟨fun n => (hc.2.1 y).1 _, fun n m h => (hc.2.1 y).2 _ _ (inj h)⟩, fun n => hc.2.2 _⟩
  exact ⟨C, frame_for (fun n v i' => (continuous_apply i').comp ((continuous_apply v).comp ((continuous_apply _).comp cF))) (fun y n => threePolytope_iff.1 ((hF y).1 _)) C⟩

omit [Fintype J] in
/-- **Other corners.** Two frame maps `M`, `M'` of one pair, for the same forms and two choices of the corners: `M'` is homotopic to `N⁻¹ M N'` with constant invertible matrices `N`, `N'`. -/
theorem corners_hom {W : Fin 2 → Type} [∀ n, Fintype (W n)] {L' : ∀ n, Set (Set (W n))} {g : S → ∀ n, W n → EV 5} (cg : ∀ n v i, Continuous fun y => g y n v i) (K : ∀ y n, Fac3 (L' n) (g y n)) {l : Fin 2 → S → EV 5} {a b c d a' b' c' d' : ∀ n, W n}
    (h : IsChoice (ContinuousFunctions S) L' g l a b c d) (h' : IsChoice (ContinuousFunctions S) L' g l a' b' c' d') {M M' : S → M3} (cM : Continuous M) (dM : ∀ y, (M y).det ≠ 0) (r : IsPairFrameMapFor g l a b c d M) (r' : IsPairFrameMapFor g l a' b' c' d' M') :
    ∃ N N' : M3, N.det ≠ 0 ∧ N'.det ≠ 0 ∧ HomotopicInGL3 M' fun y => N⁻¹ * M y * N' := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨1, 1, by simp, by simp, hom_of (fun _ => 1) continuous_const (fun _ => by simp) (fun y => hS.elim y) fun y => hS.elim y⟩
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 h
  obtain ⟨-, -, h3'⟩ := choice_iff.1 h'
  have J2 : 2 ≤ Fintype.card (Fin 2) := by simp
  let sg : S → EV 5 := fun y => sgm fun n => l n y
  have hD := isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3
  have hc : HC (Cts S) (Cts (I × S)) := ⟨PT4.Jl.cont_cls S, PT4.Jl.cont_cls (I × S), fun f q => Continuous.comp q continuous_snd, continuous_subtype_val.comp continuous_fst⟩
  have sm : ∀ n, ∃ (N : M3) (P : S → M3) (R : I × S → M3), Continuous R ∧ (∀ x, (R x).det ≠ 0) ∧ (∀ y, R (0, y) = N) ∧ (∀ y, R (1, y) = P y) ∧
      ∀ y k, frm (sg y) (g y n) (a' n) (b' n) (c' n) (d' n) k = ∑ i, P y i k • frm (sg y) (g y n) (a n) (b n) (c n) (d n) i := fun n => by
    obtain ⟨B1, B2, C⟩ := h3 n
    obtain ⟨B3, B4, C'⟩ := h3' n
    obtain ⟨s, -, P, ⟨R, r1, r2, r3, r4⟩, e⟩ := cor_sim hc (g := fun y => g y n) (l := sg) (fun v i => cg n v i) hD.sF (fun y => K y n) (fun y v => (hD.ch y).sg n v) C C'
    exact ⟨Js s, P, R, continuous_matrix r1, r2, r3, r4, e⟩
  obtain ⟨N, P, R, k1, k2, k3, k4, k5⟩ := sm 0
  obtain ⟨N', P', R', k1', k2', k3', k4', k5'⟩ := sm 1
  obtain ⟨y0⟩ := hS
  have key : ∀ y, P y * M' y = M y * P' y := fun y => by
    obtain ⟨B1, B2, C⟩ := h3 0
    have li := Fintype.linearIndependent_iff.1 (PT4.Jl.frm_li (K y 0) ((hD.ch y).sg 0) C)
    ext i k
    refine sub_eq_zero.1 (li (fun i => (P y * M' y) i k - (M y * P' y) i k) ?_ i)
    simp only [sub_smul, Finset.sum_sub_distrib]
    refine sub_eq_zero.2 ?_
    have e1 : frm (sg y) (g y 1) (a' 1) (b' 1) (c' 1) (d' 1) k = ∑ i, (P y * M' y) i k • frm (sg y) (g y 0) (a 0) (b 0) (c 0) (d 0) i := by
      refine (r' y k).trans ?_
      show ∑ m, M' y m k • frm (sg y) (g y 0) (a' 0) (b' 0) (c' 0) (d' 0) m = _
      simp only [k5 y, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    have e2 : frm (sg y) (g y 1) (a' 1) (b' 1) (c' 1) (d' 1) k = ∑ i, (M y * P' y) i k • frm (sg y) (g y 0) (a 0) (b 0) (c 0) (d 0) i := by
      rw [k5' y k]
      have r1 : ∀ m, frm (sg y) (g y 1) (a 1) (b 1) (c 1) (d 1) m = ∑ i, M y i m • frm (sg y) (g y 0) (a 0) (b 0) (c 0) (d 0) i := fun m => r y m
      simp only [r1, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    exact e1.symm.trans e2
  have ci : Continuous fun x => (R x)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (k1.matrix_det.inv₀ k2).smul k1.matrix_adjugate
  refine ⟨N, N', k3 y0 ▸ k2 (0, y0), k3' y0 ▸ k2' (0, y0), HomotopicInGL3.symm (hom_of (fun x => (R x)⁻¹ * M x.2 * R' x) ((ci.matrix_mul (cM.comp continuous_snd)).matrix_mul k1') (fun x => ?_) (fun y => ?_) fun y => ?_)⟩
  · rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (isUnit_iff_ne_zero.1 ((R x).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.2 (k2 x)))) (dM _)) (k2' x)
  · simp only [k3, k3']
  · show (R (1, y))⁻¹ * M y * R' (1, y) = M' y
    have u := (R (1, y)).nonsing_inv_mul (isUnit_iff_ne_zero.2 (k2 (1, y)))
    rw [Matrix.mul_assoc, k4' y, ← key y, ← Matrix.mul_assoc, ← k4 y, u, Matrix.one_mul]

/-- **Every frame map of the pair.** Let `A` be a joint frame map of the system, for some continuous choice, and `M` a frame map of the pair `(F_i, F_j)`, for any other continuous choice of the forms and of the corners. Then `M` is homotopic to
`N⁻¹ γ(A_i⁻¹ A_j) N'` in `GL₃(ℝ)`, where `N` and `N'` are constant invertible matrices; they belong to the change of the corners. -/
theorem pair_frame_any_choice (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) {i j : J} (ij : i ≠ j) {M : S → M3}
    (hM : IsPairFrameMap (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) M) : ∃ N N' : M3, N.det ≠ 0 ∧ N'.det ≠ 0 ∧ HomotopicInGL3 M fun y => N⁻¹ * gam ((A i y)⁻¹ * A j y) * N' := by
  obtain ⟨l, a, b, c, d, hc, r⟩ := hA
  obtain ⟨l', a', b', c', d', hc', r'⟩ := hM
  have cg2 : ∀ n v i', Continuous fun y => pairOf F i j y n v i' := fun n v i' => (continuous_apply i').comp ((continuous_apply v).comp ((continuous_apply _).comp cF))
  have K2 : ∀ y n, Fac3 (listsOf L i j n) (pairOf F i j y n) := fun y n => threePolytope_iff.1 ((hF y).1 _)
  have C : IsChoice (ContinuousFunctions S) (listsOf L i j) (pairOf F i j) l' (fun n => a (![i, j] n)) (fun n => b (![i, j] n)) (fun n => c (![i, j] n)) (fun n => d (![i, j] n)) := ⟨hc'.1, hc'.2.1, fun n => hc.2.2 _⟩
  obtain ⟨M0, r0⟩ := frame_for cg2 K2 C
  obtain ⟨f, f', q, q', ⟨T⟩⟩ := pair_frame_homotopic J2 cF hF hc r ij C r0
  have cM : Continuous M0 := by rw [show M0 = fun y => (f y).1 from funext fun y => (q y).symm]; exact continuous_subtype_val.comp f.continuous
  obtain ⟨N, N', n1, n2, h⟩ := corners_hom cg2 K2 C hc' cM (fun y => q y ▸ (f y).2) r0 r'
  refine ⟨N, N', n1, n2, h.trans (hom_of (fun x => N⁻¹ * (T x).1 * N') ((continuous_const.matrix_mul (continuous_subtype_val.comp T.continuous)).matrix_mul continuous_const) (fun x => ?_) (fun y => ?_) fun y => ?_)⟩
  · rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (isUnit_iff_ne_zero.1 (N.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.2 n1))) (T x).2) n2
  · simp only [T.apply_zero, q]
  · simp only [T.apply_one, q']

/-! ## Contractible base spaces -/

/-- If `S` is contractible, every map from `S` is homotopic to one constant. The paper does not print this. -/
theorem maps_from_contractible [ContractibleSpace S] {Y : Type*} [TopologicalSpace Y] (f : C(S, Y)) : ∃ c : Y, f.Homotopic (ContinuousMap.const S c) := by
  have := (id_nullhomotopic S).comp_right f
  rwa [ContinuousMap.comp_id] at this

/-- So the joint frame map of each continuous family over a contractible space is homotopic to one constant, for each choice of the forms and of the corners. -/
theorem joint_null_contractible [ContractibleSpace S] (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y)) {j0 : J} {A : J → S → M4} (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) :
    HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A := by
  have K : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have cg : ∀ j v i, Continuous fun y => F y j v i := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  obtain ⟨l, a, b, c, d, hc, r⟩ := hA
  obtain ⟨h1, h2, h3⟩ := choice_iff.1 hc
  have hD := isCh_stdD (PT4.Jl.cont_cls S) J2 cg K h1 h2 h3
  have o : IsOm (stdD l F a b c d) F j0 A := r
  have w := om_W K hD o
  have cA : ∀ j a b, Continuous fun y => A j y a b := by
    obtain ⟨A', k', c'⟩ := om_ex (PT4.Jl.cont_cls S) cg K hD j0
    rw [om_uniq K hD o k']; exact c'
  obtain ⟨y0, h⟩ := maps_from_contractible (ContinuousMap.id S)
  obtain ⟨H⟩ := h.symm
  have h0 : ∀ y, H (0, y) = y0 := fun y => H.apply_zero y
  have h1 : ∀ y, H (1, y) = y := fun y => H.apply_one y
  exact ⟨fun j => A j y0, fun j x => A j (H x), fun j a b => (cA j a b).comp H.continuous, fun j x => (w _).2.1 j, fun x => (w _).1, fun x => (w _).2.2, fun j y => by simp only [h0], fun j y => by simp only [h1]⟩

end pairs

/-- **Contractible base sets**, a supplement that the paper does not print. Let `S` be a compact non-empty basic set that is contractible. (1) Every continuous map from `S` to any space is homotopic to one constant. Let `F` be a regular family of systems of at
least two facets on `S`. (2) So its joint frame map is homotopic to one constant, for each choice. (3) `F` has an extension. (4) `F` is realized. -/
theorem contractible_realized {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} (hS : IsBasic S) (co : IsCompact S) [ContractibleSpace S] :
    (∀ (Y : Type) [TopologicalSpace Y] (f : C(S, Y)), ∃ c : Y, f.Homotopic (ContinuousMap.const S c)) ∧
    ∀ {J : Type} [Fintype J], 2 ≤ Fintype.card J → ∀ {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ}, IsRegularFamily L F →
      (∀ j0 A, IsJointFrameMap (ContinuousFunctions S) L F j0 A → HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) ∧ HasExtension F ∧ IsRealized F := by
  refine ⟨fun Y _ f => maps_from_contractible f, fun {J} _ J2 {V} _ {L F} hF => ?_⟩
  have cF : Continuous F := continuous_pi fun j => continuous_pi fun v => continuous_pi fun a => regular_continuous (hF.1 j v a)
  have : CompactSpace S := isCompact_iff_compactSpace.1 co
  have ne : S.Nonempty := Set.nonempty_coe_sort.1 (inferInstance : Nonempty S)
  have N : ∀ j0 A, IsJointFrameMap (ContinuousFunctions S) L F j0 A → HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A := fun j0 A hA => joint_null_contractible J2 cF hF.2 hA
  refine ⟨N, star_contractible J2 cF hF.2, ?_⟩
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨A, l, a, b, c, d, h, r⟩ := systems_frame_maps.1 ν S hS ne J J2 V L F hF j0
  have hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A := ⟨l, a, b, c, d, ⟨fun j i => (h.1 j i).1, h.2⟩, r⟩
  exact ((systems_theorem_G_a ν S hS ne co J J2 V L F hF).1 j0 A hA).2 (N j0 A hA)

end MarkedFacets.Remarks
