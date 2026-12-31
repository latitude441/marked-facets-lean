/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Challenge
public import MarkedFacets.JointPositionSteps.Main
public import MarkedFacets.TouchingFaceSteps.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Write d = D + 1. The theorem is part (b) of `PT4.Tou.touch` (D ≥ 3, `MarkedFacets/TouchingFaceSteps/Main.lean`) in the words of the paper. The marked names are the a that lie in some B_j, and the vectors of the figure are those of the X_y themselves.

`rank_same`. Two polytopes with the same names and the same faces have marked faces of the same dimensions: the dimension of a face is given by the length of a flag of faces. So each marked face has one dimension for all y.

The theorem of the library has the following proof. The forms of the facets of X_y are regular on S'. Star, over S', all sets of two or more vertices of a face that lies in no marked face. The marked faces stay faces. After these steps the vertices of a marked face are the only marked vertices of it, the unmarked vertices are connected by edges, because the boundary without the
marked faces is connected, and each marked vertex has an unmarked neighbour, because it lies in the closure of this set. It is enough to know this at one point y, because the face lattice does not depend on y. Then cut off the unmarked vertices, so that each of them is on d facets only. The construction of Theorem D (glueing at the unmarked vertices) gives one polytope P with more than N
vertices whose classes are the points of a model, and in each realization of the class y the marked vertices are those of X_y, up to one linear bijection and positive factors.

The last clause of the theorem is the inverse of the bijection of the library, with the inverse factors.

=== FIDELITY
Printed (Section 7.1, "Marked faces that may touch"): "The marked faces may also have common vertices. Let $d\ge4$, let $S'\to S$ be a model of a non-empty basic set (Definition 1.5), and let $X_y$, $y\in S$, be $d$-polytopes with the same names and the same faces whose coordinates are regular on $S'$. Mark some faces of the $X_y$, which may meet in any way. Suppose that for one $y$ the boundary of $X_y$ without the marked faces is connected and not empty, and that each vertex of a marked face lies in its closure. Then for each $N$ there are a $d$-polytope $P$ with more than $N$ vertices, a model $\theta\colon S''\to S$ and a homeomorphism $\Theta'\colon\M(P)\to S''$, regular in both directions, such that in every realization $w$ of $P$ one linear bijection of $\R^{d+1}$ takes the vectors $(a,1)$ of all marked vertices $a$ of $X_y$, $y=\theta(\Theta'([w]))$, to positive multiples of the corresponding vectors of $w$. The marked faces and their faces are faces of $P$, with the same names. The statement does not say when such a family $X_y$ exists."
Lean: `touching_faces`. Differences of the words:
1. The names of the vertices are a finite set A, and the marked faces are sets `B j` of names. There is at least one marked face, and none of them is empty. The set of the marked faces can be infinite as an index set; the faces themselves are finitely many.
2. The model S' → S is a homeomorphism `θ` from a basic set S', with coordinates that are regular on S'. The vertices of X_y are regular functions on S'.
3. "The boundary without the marked faces" is `boundaryWithout`: the topological boundary of the convex hull, without the convex hulls of the marked faces. "Connected and not empty" is `IsConnected`.
4. The vectors are (1, a) and not (a, 1).
5. "The marked faces and their faces are faces of P, with the same names" is an equivalence in Lean: a set of vertices of a marked face is a face of P if and only if it is a face of X_y. The map `e` of the marked vertices into the vertices of P is one map for all realizations, and it is injective.
6. "The statement does not say when such a family exists" is a remark and has no Lean statement.
No cited theorem and no hypothesis beyond the statement. Axioms: propext, Classical.choice, Quot.sound.
Limits. The condition on the boundary is sufficient; that it is needed is not claimed. The theorem gives a model S'' and not S itself.
Reader. A separate AI reader compared this statement with the printed text: SAME.
-/

open Module Matrix

namespace MarkedFacets.Marked.Touching

open MarkedFacets.Challenge (IsPolytope IsFace IsCombIso Realization ShapeSpace classOf IsBasic IsRegularOn IsRegularMap IsBiregular)
open PT4.Ari (Basic)
open PT4.Coo (Jd jd_ve)

/-- The boundary of the polytope with the vertices `X a`, without the marked faces, whose vertex sets are the `B j`. -/
def boundaryWithout {A J : Type} {d : ℕ} (X : A → Fin d → ℝ) (B : J → Set A) : Set (Fin d → ℝ) :=
  frontier (convexHull ℝ (Set.range X)) \ ⋃ j, convexHull ℝ (X '' B j)

/-- Polytopes with the same faces have marked faces of the same dimensions. -/
lemma rank_same {A : Type} [Fintype A] {D : ℕ} {X Y : A → Fin (D + 1) → ℝ} (hX : IsPolytope X) (hY : IsPolytope Y) (h : ∀ Z, IsFace X Z ↔ IsFace Y Z) {B : Set A} (hB : B.Nonempty) (hF : IsFace X B) :
    ∃ a : ℕ, finrank ℝ (Submodule.span ℝ (Set.range fun v : B => ((1 : ℝ), X v))) = a + 1 ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v : B => ((1 : ℝ), Y v))) = a + 1 := by
  classical
  obtain ⟨b, hb⟩ := hB
  have h0 : finrank ℝ (Submodule.span ℝ (Set.range fun v : B => ((1 : ℝ), X v))) ≠ 0 := fun q => by
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun v : B => ((1 : ℝ), X v))) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have q1 := Submodule.finrank_eq_zero.1 q
    have q2 : ((1 : ℝ), X b) ∈ Submodule.span ℝ (Set.range fun v : B => ((1 : ℝ), X v)) := Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
    rw [q1, Submodule.mem_bot] at q2
    exact PT4.Jp.hom_ne X b q2
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have M : PT4.Jp.Marked (J := Unit) (V := fun _ => B) (fun _ => {Z | IsFace X ((fun v : B => (v : A)) '' Z)}) (fun _ => a) X (fun _ v => (v : A)) :=
    ⟨hX, ⟨fun _ => Subtype.val_injective, fun i j ij => absurd (Subsingleton.elim i j) ij, fun _ => by rw [Subtype.range_coe]; exact hF, fun _ => ha⟩, fun _ _ => Iff.rfl⟩
  refine ⟨a, ha, (PT4.Jp.mkd_comb M hY fun Z => ?_).2.1.rk ()⟩
  rw [show (Equiv.refl A) '' Z = Z from Set.image_id Z]; exact h Z

/-- **Section 7.1, marked faces that may touch.** Let `d ≥ 4`, let `θ : S' → S` be a model of a non-empty basic set, and let `X y`, `y ∈ S`, be `d`-polytopes with the same names and the same faces whose coordinates are regular on `S'`.
Let `B j` be the vertex sets of marked faces of the `X y`, which may meet in any way. Suppose that for one `y` the boundary of `X y` without the marked faces is connected and not empty, and that each vertex of a marked face
lies in its closure. Then for each `N` there are a `d`-polytope `P` with more than `N` vertices, a model `η : S'' → S` and a homeomorphism `Θ'` from the shape space of `P` onto `S''`, regular in both directions, such that in
every realization `w` of `P` one linear bijection takes the vectors `(1, X y a)` of all marked vertices, `y = η (Θ' [w])`, to positive multiples of the corresponding vectors `(1, w (e a))`. The map `e` takes the marked faces,
and their faces, to faces of `P`. -/
theorem touching_faces (d : ℕ) (hd : 4 ≤ d) {ν ν' : Type} [Fintype ν] [Fintype ν'] {S : Set (ν → ℝ)} {S' : Set (ν' → ℝ)} (hS : IsBasic S) (ne : S.Nonempty) (hS' : IsBasic S') (θ : S' ≃ₜ S) (hθ : IsRegularMap θ)
    {A : Type} [Fintype A] {X : S → A → Fin d → ℝ} (reg : ∀ a k, IsRegularOn S' fun y' => X (θ y') a k) (pol : ∀ y, IsPolytope (X y)) (same : ∀ y y' Z, IsFace (X y) Z ↔ IsFace (X y') Z)
    {J : Type} [Nonempty J] {B : J → Set A} (hB : ∀ j, (B j).Nonempty) (face : ∀ y j, IsFace (X y) (B j))
    (free : ∃ y, IsConnected (boundaryWithout (X y) B) ∧ ∀ j, ∀ a ∈ B j, X y a ∈ closure (boundaryWithout (X y) B)) (N : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : {a // ∃ j, a ∈ B j} → U) (ν'' : Type) (_ : Fintype ν'') (S'' : Set (ν'' → ℝ)) (η : S'' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S''),
      IsPolytope P ∧ N < Fintype.card U ∧ Function.Injective e ∧ (∀ y j, ∀ Z ⊆ B j, IsFace P (e '' {a | a.1 ∈ Z}) ↔ IsFace (X y) Z) ∧ IsBasic S'' ∧ IsRegularMap η ∧ IsBiregular Θ' ∧
      ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : {a // ∃ j, a ∈ B j} → ℝ),
        ∀ a, 0 < k a ∧ T (1, X (η (Θ' (classOf w))) a.1) = k a • ((1, w.1 (e a)) : ℝ × (Fin d → ℝ)) := by
  classical
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨E, H, h0⟩ := hS
  obtain ⟨E', H', h0'⟩ := hS'
  have h0 : S = Basic E H := h0
  have h0' : S' = Basic E' H' := h0'
  subst h0 h0'
  let y1 : Basic E H := ⟨_, ne.some_mem⟩
  let M : Type := {a // ∃ j, a ∈ B j}
  let B' : J → Set M := fun j => {m | m.1 ∈ B j}
  have im : ∀ j, (Subtype.val : M → A) '' B' j = B j := fun j => by
    ext a; exact ⟨fun ⟨m, hm, h⟩ => h ▸ hm, fun ha => ⟨⟨a, j, ha⟩, ha, rfl⟩⟩
  have rg : ∀ y j, (Set.range fun v : B' j => ((1 : ℝ), X y v.1.1)) = Set.range fun v : B j => ((1 : ℝ), X y v) := fun y j => by
    ext p; exact ⟨fun ⟨v, hv⟩ => ⟨⟨v.1.1, v.2⟩, hv⟩, fun ⟨v, hv⟩ => ⟨⟨⟨v.1, j, v.2⟩, v.2⟩, hv⟩⟩
  have rk : ∀ j, ∃ a : ℕ, ∀ y, finrank ℝ (Submodule.span ℝ (Set.range fun v : B' j => ((1 : ℝ), X y v.1.1))) = a + 1 := fun j => by
    obtain ⟨a, ha, -⟩ := rank_same (pol y1) (pol y1) (same y1 y1) (hB j) (face y1 j)
    refine ⟨a, fun y => ?_⟩
    obtain ⟨b, hb, hb'⟩ := rank_same (pol y1) (pol y) (same y1 y) (hB j) (face y1 j)
    rw [rg, hb', ← hb, ha]
  choose a ha using rk
  let L : ∀ j, Set (Set (B' j)) := fun j => {Z | IsFace (X y1) ((fun v : B' j => v.1.1) '' Z)}
  have tab : PT4.Tou.TabT (D := D) θ B' a L X Subtype.val := by
    refine ⟨hθ, reg, pol, fun y y' Z => ?_, fun y => ⟨Subtype.val_injective, fun j => ?_, fun j => ha j y, fun j Z => same y y1 _⟩⟩
    · rw [show (Equiv.refl A) '' Z = Z from Set.image_id Z]; exact same y y' Z
    · rw [im]; exact face y j
  have out : ∀ y, PT4.Tou.outT (X y) B' Subtype.val = boundaryWithout (X y) B := fun y => by simp only [PT4.Tou.outT, boundaryWithout, im]
  obtain ⟨y2, f1, f2⟩ := free
  have fr : PT4.Tou.FreeT (X y2) B' Subtype.val := by
    refine ⟨by rw [out]; exact f1, fun m => ?_⟩
    obtain ⟨j, hj⟩ := m.2
    rw [out]; exact f2 j _ hj
  obtain ⟨U, fU, Q, e, s, fs, E2, H2, η, R, hN, K⟩ := (PT4.Tou.touch (by omega) ν E H ne M J B' a L (fun y m => Jd (PT4Fin.hom (X y) m.1)) fun m => m.2).2.1 A X Subtype.val ν' E' H' θ tab
    (fun y => ⟨Jd, fun _ => 1, fun m => ⟨one_pos, (one_smul _ _).symm⟩⟩) ⟨y2, fr⟩ N
  obtain ⟨Θ, ⟨Θ', t1, rfl⟩, -, t2⟩ := K y1
  refine ⟨U, fU, Q y1, e, s, fs, _, η, Θ', R.pol y1, hN, (R.fig y1).inj, fun y j Z hZ => ?_, ⟨E2, H2, rfl⟩, R.mod, t1, fun w => ?_⟩
  · have h1 := (R.fig y1).ls j {v | v.1.1 ∈ Z}
    have e1 : (fun v : B' j => e v) '' {v | v.1.1 ∈ Z} = e '' {a | a.1 ∈ Z} := by
      ext u; exact ⟨fun ⟨v, hv, h⟩ => ⟨v.1, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨⟨v, hZ hv⟩, hv, h⟩⟩
    have e2 : (fun v : B' j => v.1.1) '' {v | v.1.1 ∈ Z} = Z := by
      ext u; exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun hu => ⟨⟨⟨u, j, hZ hu⟩, hZ hu⟩, hu, rfl⟩⟩
    rw [e1] at h1
    refine h1.trans ?_
    show IsFace (X y1) _ ↔ _
    rw [e2]; exact same y1 y Z
  · obtain ⟨T, c, hc⟩ := t2 w
    refine ⟨Jd.trans T.symm, fun m => (c m)⁻¹, fun m => ⟨inv_pos.2 (hc m).1, ?_⟩⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, map_smul]
    refine Eq.trans ?_ (congrArg (fun z => (c m)⁻¹ • z) (hc m).2).symm
    rw [smul_smul, inv_mul_cancel₀ (hc m).1.ne', one_smul]; rfl

end MarkedFacets.Marked.Touching
