/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.NewFans

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, part (4) of the proof of (∗): the new cones form a complete fan, with a table that does not depend on y

PRINTED (part (4)): "Choose ϱ₀ so small that Υ_y is linear on the thin collars, take a fine subdivision with the rule for collars, and apply Step 10.f. The result is a straight family for F." Step 10.f needs "complete fans with one table"; this file proves that the new cones are such fans.

HAND PROOF. Let ϱ₀ = s_j with 0 < s_j < ϱ_j. The new names are: the vertices of the K_j; the lists of the edgewise subdivision, on the old names and one new name for each vertex on the level 1 + ϱ₀; one name for the mean of each frustum of a thin collar.
(a) `pieces_div`. The pieces are the cones outside the collars (table `Others`) and, for each j, the outer frusta between the levels 1 + ϱ₀ and 1 + ϱ, divided by the order of the names. Each is a division. A common point of an outside cone and an outer frustum is on the level 1 + ϱ and has a list on the outer vertices of one face, which is in both tables; pieces of different collars meet in 0. So the pieces are one division, and so is its edgewise subdivision.
(b) The thin collar of K_j, between the levels 1 and 1 + ϱ₀, is divided by the rule for collars (`collar_rule`). It meets the pieces only in the level 1 + ϱ₀. There the rule has the trace of the edgewise subdivision, so a common point has a list in both tables (`low_point`). So all simplicial cones are one division.
(c) `new_fan`. The conditions of `fan_of` hold for the cones over the K_j. Cover: each x is in a cone of full dimension of the old fan; if this is a cell of the collar j, the level of x decides between the cone over K_j, the thin collar and the outer frusta; if not, x is in an outside cone, by `clean`. Boundary: a point of a simplicial cone that is in the cone over K_j has level 1 or is 0, and its only list is the one on a face of K_j. Faces: the parts of the vertices of K_j in the table are the parts of the triangles. For A in the triangle B the form M(1 - h_B) + l is zero exactly on A, if l is 0 on A and 1 on B - A and M is large; the converse is `face_tri`.

FIDELITY. `NewTable` is the printed list of cones: K_j is not divided, the thin collars are divided by the rule for collars, and all other cells by the edgewise subdivision with the number r. The definition of `NewTable` has only e, o (names), T (triangles), 𝒦 (the old table), the order of the names and r. It does not have the positions u, c, N, d, s, ϱ. So for fans of part (3) with one table 𝒦 the new fans have one table: this is the printed "one table". `mono` says that the names of each collar have the order of all names; such orders exist (file `GrowthStraight`). The second conclusion of `new_fan` says that all cones other than those over the K_j are simplicial. Clean: only the three standard axioms, no cited theorem.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `new_fan` SAME as the rule for the collars with part (4), for "complete fans with one table": the same rule, a complete fan, simplicial new cones, and a table without the point y. Not in it: the bounds for the size and the shape of the new cones, which Step 10.f needs; they are in `new_cones` (file `CollarSecant`).
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PL.M6.Secant (cone)

set_option linter.unusedSectionVars false

-- all images of finite sets in this file use one (classical) decision of equality
attribute [-instance] instDecidableEqSum LinearOrder.toDecidableEq instDecidableEqSigma

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] [∀ j, LinearOrder (V j)] {F : J → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)] {W : Type} [Fintype W]

/-- the old names, and one new name for each vertex on the level `1 + ϱ₀` of a collar -/
def Names (W : Type) {J : Type} (V : J → Type) : Type := W ⊕ Σ j, V j

noncomputable instance : Fintype (Names W V) := inferInstanceAs (Fintype (W ⊕ Σ j, V j))

/-- an old name -/
def oldName (V : J → Type) (w : W) : Names W V := Sum.inl w

theorem oldName_inj : Function.Injective (oldName (W := W) V) := Sum.inl_injective

/-- the names of the vertices of the outer frusta of the collar `j`: new names on the level `1 + ϱ₀`, old names on the level `1 + ϱ` -/
def outerNames (o : ∀ j, V j → W) (j : J) : Two (V j) → Names W V := Sum.elim (fun a => .inr ⟨j, a⟩) fun a => .inl (o j a)

/-- **The simplicial cones before the edgewise subdivision**: the cones outside the collars, and the outer frusta divided by the order of the names. -/
def Pieces (e o : ∀ j, V j → W) (T : ∀ j, Set (Finset (V j))) (𝒦 : Set (Set W)) [∀ j, LinearOrder (Two (V j))] : Option J → Set (Finset (Names W V))
  | none => Rename (oldName V) (Others e 𝒦)
  | some j => Rename (outerNames o j) (Stair (faces (T j)))

/-- the generators before the edgewise subdivision -/
noncomputable def piecePos (u : W → E) (c : J → E) (N : ∀ j, F j →ₗ[ℝ] E) (d : ∀ j, V j → F j) (s : J → ℝ) : Names W V → E := Sum.elim u fun x => c x.1 + N x.1 ((1 + s x.1) • d x.1 x.2)

section
variable [LinearOrder (Names W V)]

/-- **The names of the rays of the new fan**: the vertices of the `K_j`, the vertices of the edgewise subdivision, and one mean for each frustum of a thin collar. -/
noncomputable abbrev NewNames (W : Type) [Fintype W] {J : Type} [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (r : ℕ) : Type := (Σ j, V j) ⊕ Lists (Names W V) r ⊕ Σ j, Finset (V j)

variable {r : ℕ}

theorem outerNames_inj {o : ∀ j, V j → W} (oi : ∀ j, Function.Injective (o j)) (j : J) : Function.Injective (outerNames o j) := by
  rintro (a | a) (b | b) h
  · have := Sum.inr_injective h; simp at this; rw [this]
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · rw [oi j (Sum.inl_injective h)]

/-- the names of the thin collar `j` among the names of the new fan -/
noncomputable def thinNames [∀ j, LinearOrder (Two (V j))] {o : ∀ j, V j → W} (oi : ∀ j, Function.Injective (o j)) (r : ℕ) (j : J) : V j ⊕ Low (V j) r ⊕ Finset (V j) → NewNames W V r :=
  Sum.map (fun a => ⟨j, a⟩) (Sum.map (fun n => extL (outerNames_inj oi j) n.1) fun B => ⟨j, B⟩)

theorem thinNames_inj [∀ j, LinearOrder (Two (V j))] {o : ∀ j, V j → W} (oi : ∀ j, Function.Injective (o j)) (j : J) : Function.Injective (thinNames (V := V) oi r j) := by
  refine Function.Injective.sumMap (fun a b h => by simpa using h) (Function.Injective.sumMap (fun a b h => Subtype.ext (extL_inj _ h)) fun a b h => by simpa using h)

/-- **The table of the simplicial cones of the new fan**: the edgewise subdivision of the pieces, and the thin collars divided by the rule. It depends on the names, on their order, on the table of the old fan and on `r` only. -/
noncomputable def NewSimplices (e o : ∀ j, V j → W) (oi : ∀ j, Function.Injective (o j)) (T : ∀ j, Set (Finset (V j))) (𝒦 : Set (Set W)) [∀ j, LinearOrder (Two (V j))] (r : ℕ) : Option J → Set (Finset (NewNames W V r))
  | none => Rename (fun n => .inr (.inl n)) (Edge (⋃ i, Pieces e o T 𝒦 i) r)
  | some j => Rename (thinNames oi r j) {σ | Simplex (faces (T j)) (LowTable (faces (T j)) r) lowCar lowTop σ}

/-- **The table of the new fan**: the cones over the `K_j`, which are not divided, and the simplicial cones. -/
def NewTable (e o : ∀ j, V j → W) (oi : ∀ j, Function.Injective (o j)) (T : ∀ j, Set (Finset (V j))) (𝒦 : Set (Set W)) [∀ j, LinearOrder (Two (V j))] (r : ℕ) : Set (Set (NewNames W V r)) :=
  {s | ∃ j, s = Set.range fun a : V j => (Sum.inl ⟨j, a⟩ : NewNames W V r)} ∪ {s | ∃ σ ∈ ⋃ i, NewSimplices e o oi T 𝒦 r i, s = (σ : Set _)}

/-- the generators of the new fan -/
noncomputable def newPos (u : W → E) (c : J → E) (N : ∀ j, F j →ₗ[ℝ] E) (d : ∀ j, V j → F j) [∀ j, LinearOrder (Two (V j))] (s ϱ : J → ℝ) (r : ℕ) : NewNames W V r → E :=
  Sum.elim (fun x => c x.1 + N x.1 (d x.1 x.2)) (Sum.elim (place (piecePos u c N d s)) fun x => c x.1 + N x.1 (mid (d x.1) (fun n : Low (V x.1) r => place (level (d x.1) 0 (s x.1) (ϱ x.1)) n.1) lowTop x.2))

variable {e o : ∀ j, V j → W} {T : ∀ j, Set (Finset (V j))} {𝒦 : Set (Set W)} {u : W → E} {c : J → E} {g : J → E →ₗ[ℝ] ℝ} {N : ∀ j, F j →ₗ[ℝ] E} {d : ∀ j, V j → F j} {h : ∀ j, Finset (V j) → F j →ₗ[ℝ] ℝ} {ϱ s : J → ℝ}

theorem con_meet {j : J} (H : CollarFan e o T 𝒦 u c g N d h ϱ) {X X' : Set (F j)} {x : E} (h1 : x ∈ Con (c j) (N j) X) (h2 : x ∈ Con (c j) (N j) X') : x = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ z ∈ X, z ∈ X' ∧ x = t • (c j + N j z) := by
  rcases h1 with q | ⟨t, t0, z, hz, rfl⟩
  · exact .inl q
  rcases h2 with q | ⟨t', t0', z', hz', q⟩
  · exact .inl q
  have g1 := congrArg (g j) q
  simp only [map_smul, map_add, H.gc, H.gn, add_zero, smul_eq_mul, mul_one] at g1
  subst g1
  have := H.ni j (add_left_cancel (smul_right_injective E t0.ne' q))
  exact .inr ⟨t, t0, z, hz, this ▸ hz', rfl⟩

theorem con_mono {j : J} {X X' : Set (F j)} (k : X ⊆ X') : Con (c j) (N j) X ⊆ Con (c j) (N j) X' := fun _ hx => hx.imp id fun ⟨t, t0, z, hz, q⟩ => ⟨t, t0, z, k hz, q⟩

theorem shell_mono {V F : Type} [Fintype V] [LinearOrder V] [AddCommGroup F] [Module ℝ F] {d : V → F} {T : Set (Finset V)} {s t s' t' : ℝ} (h1 : s' ≤ s) (h2 : t ≤ t') : Shell d 0 T s t ⊆ Shell d 0 T s' t' := fun _ ⟨z, z0, z1, z2, z3, q⟩ => ⟨z, z0, z1, by linarith, by linarith, q⟩

variable [∀ j, LinearOrder (Two (V j))] (H : CollarFan e o T 𝒦 u c g N d h ϱ) (s0 : ∀ j, 0 < s j) (sϱ : ∀ j, s j < ϱ j)

include H in
theorem CollarFan.o_inj (j : J) : Function.Injective (o j) := fun a a' q => out_inj.1 (H.two_inj j (a₁ := out a) (a₂ := out a') q)

theorem piecePos_outer (H : CollarFan e o T 𝒦 u c g N d h ϱ) (j : J) (i : Two (V j)) : piecePos u c N d s (outerNames o j i) = c j + N j (level (d j) 0 (s j) (ϱ j) i) := by
  rcases i with a | a
  · show c j + N j ((1 + s j) • d j a) = c j + N j (0 + (1 + s j) • (d j a - 0)); rw [sub_zero, zero_add]
  · show u (o j a) = c j + N j (0 + (1 + ϱ j) • (d j a - 0)); rw [H.outer, sub_zero, zero_add]

/-- the cones that the pieces fill -/
def pieceSet (e : ∀ j, V j → W) (T : ∀ j, Set (Finset (V j))) (𝒦 : Set (Set W)) (u : W → E) (c : J → E) (N : ∀ j, F j →ₗ[ℝ] E) (d : ∀ j, V j → F j) (s ϱ : J → ℝ) : Option J → Set E
  | none => {x | ∃ w, Cw (Others e 𝒦) w ∧ x = ∑ i, w i • u i}
  | some j => Con (c j) (N j) (Shell (d j) 0 (T j) (s j) (ϱ j))

theorem empty_faces {V F : Type} [Fintype V] [LinearOrder V] [AddCommGroup F] [Module ℝ F] {d : V → F} {T : Set (Finset V)} {h : Finset V → F →ₗ[ℝ] ℝ} (K : Body3 d 0 T h) : ∅ ∈ faces T := by
  obtain ⟨B, hB⟩ := K.ne; exact ⟨B, hB, empty_subset _⟩

theorem empty_stair {V : Type} [Fintype V] [LinearOrder V] [LinearOrder (Two V)] {F : Set (Finset V)} (h : ∅ ∈ F) : ∅ ∈ Stair F := ⟨by rw [show under (∅ : Finset (Two V)) = ∅ by ext a; simp [under]]; exact h, by simp⟩

include H s0 sϱ

/-- the cone over the part of the collar outside the level `1 + ϱ₀` is in the frusta. A step. -/
theorem piece_cell {j : J} {x : E} (hx : x ∈ Con (c j) (N j) (Shell (d j) 0 (T j) (s j) (ϱ j))) : ∃ t, IsCell e o T j t ∧ x ∈ cone u t := H.shell_cell (con_mono (shell_mono (s0 j).le le_rfl) hx)

theorem thin_cell {j : J} {x : E} (hx : x ∈ Con (c j) (N j) (Shell (d j) 0 (T j) 0 (s j))) : ∃ t, IsCell e o T j t ∧ x ∈ cone u t := H.shell_cell (con_mono (shell_mono le_rfl (sϱ j).le) hx)

/-- **The pieces are one simplicial fan outside the thin collars.** A step. -/
theorem pieces_div [Nonempty J] : CDiv (piecePos u c N d s) (⋃ i, Pieces e o T 𝒦 i) (⋃ i, pieceSet e T 𝒦 u c N d s ϱ i) := by
  have hs : ∀ j, 0 < 1 + s j := fun j => by have := s0 j; linarith
  have D : ∀ i, CDiv (piecePos u c N d s) (Pieces e o T 𝒦 i) (pieceSet e T 𝒦 u c N d s ϱ i) := by
    rintro (_ | j)
    · exact H.old_div.rename oldName_inj fun i => rfl
    · exact (cdiv_of (frusta_division (H.body j) (hs j) (sϱ j)) (empty_stair (empty_faces (H.body j))) (H.ni j) (H.gc j) (H.gn j)).rename (outerNames_inj H.o_inj j) (piecePos_outer H j)
  have zero : ∀ i j, ∃ w, Cw (Pieces e o T 𝒦 i) w ∧ Cw (Pieces e o T 𝒦 j) w ∧ (0 : E) = ∑ a, w a • piecePos u c N d s a := fun i j => ⟨_, cw_zero (D i).empty, cw_zero (D j).empty, by simp⟩
  have key : ∀ j, ∀ x ∈ pieceSet e T 𝒦 u c N d s ϱ none, x ∈ pieceSet e T 𝒦 u c N d s ϱ (some j) → ∃ w, Cw (Pieces e o T 𝒦 none) w ∧ Cw (Pieces e o T 𝒦 (some j)) w ∧ x = ∑ a, w a • piecePos u c N d s a := by
    rintro j _ ⟨w, hw, rfl⟩ h2
    obtain ⟨t, ht, m⟩ := piece_cell H s0 sϱ h2
    obtain ⟨β, b0, b1, b2, -⟩ := H.old_cell hw ht m
    refine ⟨Function.extend (oldName V) w 0, ⟨ext_nn oldName_inj hw.nn, _, hw.tab, ext_supp oldName_inj w⟩, ⟨ext_nn oldName_inj hw.nn, (supp β).image out, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have : under ((supp β).image out) = supp β := by
        ext a; rw [mem_under, mem_image, mem_image]
        exact ⟨fun k => by
          rcases k with ⟨a', -, q⟩ | ⟨a', h, q⟩
          · exact absurd q.symm (inn_out a a')
          · exact out_inj.1 q ▸ h, fun k => .inr ⟨a, k, rfl⟩⟩
      rw [this]; exact b1
    · intro a b _ ha; obtain ⟨a', -, q⟩ := mem_image.1 ha; exact absurd q.symm (inn_out a a')
    · rw [ext_supp oldName_inj, b2, ext_supp (H.o_inj j), image_image, image_image]; rfl
    · rw [ext_sum oldName_inj]; rfl
  refine CDiv.union D ?_
  rintro (_ | i) (_ | j) ij x h1 h2
  · exact absurd rfl ij
  · exact key j x h1 h2
  · obtain ⟨w, a, b, q⟩ := key i x h2 h1; exact ⟨w, b, a, q⟩
  · obtain ⟨t, ht, m⟩ := piece_cell H s0 sϱ h1
    obtain ⟨t', ht', m'⟩ := piece_cell H s0 sϱ h2
    rw [H.apart (fun q => ij (congrArg some q)) ht ht' m m']; exact zero _ _

omit s0 sϱ in
theorem newPos_thin {r : ℕ} (r0 : 0 < r) (j : J) (i : V j ⊕ Low (V j) r ⊕ Finset (V j)) : newPos u c N d s ϱ r (thinNames H.o_inj r j i) = c j + N j (pos (d j) (fun n : Low (V j) r => place (level (d j) 0 (s j) (ϱ j)) n.1) lowTop i) := by
  rcases i with a | n | B
  · rfl
  · show place (piecePos u c N d s) (extL _ n.1) = c j + N j (place (level (d j) 0 (s j) (ϱ j)) n.1)
    have r0' : (r : ℝ) ≠ 0 := by exact_mod_cast r0.ne'
    have o1 : ∑ w, (n.1.at w : ℝ) / r = 1 := by rw [← sum_div, div_eq_one_iff_eq r0']; exact_mod_cast n.1.2
    rw [place_ext _ (P := fun i => c j + N j (level (d j) 0 (s j) (ϱ j) i)) (piecePos_outer H j)]
    unfold place; rw [sum_chart, o1, one_smul]
  · rfl

omit [∀ j, LinearOrder (Two (V j))] H s0 sϱ in
/-- a combination of points of a convex set in the hyperplane is in the cone over it. A step. -/
theorem con_of {j : J} {X : Set (F j)} (cv : Convex ℝ X) (n0 : X.Nonempty) {A : Type} [Fintype A] {v : A → E} {w : A → ℝ} (w0 : ∀ i, 0 ≤ w i) (key : ∀ i ∈ supp w, ∃ z ∈ X, v i = c j + N j z) : ∑ i, w i • v i ∈ Con (c j) (N j) X := by
  obtain ⟨z0, hz0⟩ := n0
  choose! z hz ez using key
  rcases (Finset.sum_nonneg fun i (_ : i ∈ univ) => w0 i).eq_or_lt with q | q
  · left; rw [all_zero w0 q.symm]; simp
  · refine .inr ⟨_, q, ∑ i, ((∑ i, w i)⁻¹ * w i) • (if i ∈ supp w then z i else z0), cv.sum_mem (fun i _ => mul_nonneg (inv_pos.2 q).le (w0 i)) (by rw [← mul_sum, inv_mul_cancel₀ q.ne']) fun i _ => by split_ifs with k; exacts [hz i k, hz0], ?_⟩
    simp only [mul_smul, ← smul_sum]
    rw [map_smul, smul_add, smul_smul, mul_inv_cancel₀ q.ne', one_smul, ← sum_chart]
    refine sum_congr rfl fun i _ => ?_
    by_cases k : i ∈ supp w
    · rw [ite_eq_left k, ez i k]
    · rw [show w i = 0 by by_contra l; exact k (mem_supp.2 l), zero_smul, zero_smul]

omit [∀ j, LinearOrder (Two (V j))] s0 sϱ in
/-- the cells of the collar are in the cone over `c + (1 + ϱ)(K - c)`. A step. -/
theorem cell_con {j : J} {t : Set W} (ht : IsCell e o T j t) {x : E} (hx : x ∈ cone u t) : x ∈ Con (c j) (N j) {z | ∀ B ∈ T j, h j B z ≤ 1 + ϱ j} := by
  have r0 := H.pos j
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
  have v : ∀ a, ∀ B ∈ T j, h j B (d j a) ≤ 1 := fun a B hB => by have := ((H.body j).form B hB a).1; rwa [sub_zero] at this
  have cv : Convex ℝ {z | ∀ B ∈ T j, h j B z ≤ 1 + ϱ j} := by
    intro x hx y hy a b ha hb ab B hB
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx B hB) ha; have h2 := mul_le_mul_of_nonneg_left (hy B hB) hb
    calc _ ≤ a * (1 + ϱ j) + b * (1 + ϱ j) := by linarith
      _ = 1 + ϱ j := by rw [← add_mul, ab, one_mul]
  refine con_of cv ⟨0, fun B _ => by rw [map_zero]; linarith⟩ w0 fun i hi => ?_
  · obtain ⟨k, hk⟩ := cell_names ht (w1 i hi)
    rcases k with a | a
    · exact ⟨d j a, fun B hB => by linarith [v a B hB], by rw [← hk]; exact H.inner j a⟩
    · exact ⟨(1 + ϱ j) • d j a, fun B hB => by rw [map_smul, smul_eq_mul]; nlinarith [v a B hB], by rw [← hk]; exact H.outer j a⟩

omit [∀ j, LinearOrder (Two (V j))] s0 sϱ in
/-- an affine function on the hyperplane is a linear form on the space. A step. -/
theorem lift_form (j : J) (α : ℝ) (l : F j →ₗ[ℝ] ℝ) : ∃ φ : E →ₗ[ℝ] ℝ, ∀ z, φ (c j + N j z) = α + l z := by
  let m : ℝ × F j →ₗ[ℝ] E := (LinearMap.toSpanSingleton ℝ E (c j)).coprod (N j)
  have hm : ∀ t z, m (t, z) = t • c j + N j z := fun t z => by simp [m]
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective m (LinearMap.ker_eq_bot'.2 fun ⟨t, z⟩ q => by
    rw [hm] at q
    have g1 := congrArg (g j) q
    rw [map_add, map_smul, H.gc, H.gn, map_zero] at g1
    have t0 : t = 0 := by simpa using g1
    subst t0
    rw [zero_smul, zero_add] at q
    rw [H.ni j (q.trans (map_zero _).symm)]; rfl)
  refine ⟨((LinearMap.toSpanSingleton ℝ ℝ α).coprod l) ∘ₗ φ, fun z => ?_⟩
  have : φ (c j + N j z) = (1, z) := by
    rw [show c j + N j z = m (1, z) by rw [hm, one_smul]]; exact LinearMap.congr_fun hφ (1, z)
  rw [LinearMap.comp_apply, this]; simp

/-- the generators of the undivided cone over `K_j` -/
noncomputable def capNames (W : Type) [Fintype W] {J : Type} [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (r : ℕ) (j : J) (a : V j) : NewNames W V r := .inl ⟨j, a⟩

omit H s0 sϱ [∀ j, LinearOrder (Two (V j))] [∀ j, LinearOrder (V j)] [LinearOrder (Names W V)] in
theorem capNames_inj {r : ℕ} (j : J) : Function.Injective (capNames W V r j) := fun a b h => by simpa [capNames] using h

/-- **Section 10, end of part (4) of the proof of (∗): the new cones form a complete fan.** The old fan is a fan of part (3); `s j` is the constant ϱ₀. -/
theorem new_fan [Nonempty J] (mono : ∀ j (a b : Two (V j)), outerNames o j a ≤ outerNames o j b ↔ a ≤ b) {r : ℕ} (r0 : 0 < r) (oi : ∀ j, Function.Injective (o j)) :
    PL.M6.Secant.IsFan (newPos u c N d s ϱ r) (NewTable e o oi T 𝒦 r) ∧ ∀ σ ∈ ⋃ i, NewSimplices e o oi T 𝒦 r i, LinearIndependent ℝ fun i : σ => newPos u c N d s ϱ r i := by
  have cr := fun j => collar_rule (H.body j) (s0 j) (outer_of_edge (H.body j) (s0 j) (sϱ j) r0)
  have caps : ∀ j, ∀ A : Finset (V j), A.image Sum.inl ∈ {σ | Simplex (faces (T j)) (LowTable (faces (T j)) r) lowCar lowTop σ} ↔ A ∈ faces (T j) := fun j A => by
    rw [← (cr j).2.2.2.2.1 A]; exact simplex_iff (fun a => by simp) (fun a => by simp) fun a => by simp
  have lows : ∀ j, ∀ A : Finset (Low (V j) r), A.image (fun n => Sum.inr (Sum.inl n)) ∈ {σ | Simplex (faces (T j)) (LowTable (faces (T j)) r) lowCar lowTop σ} ↔ A ∈ LowTable (faces (T j)) r := fun j A => by
    rw [← (cr j).2.2.2.2.2 A]; exact simplex_iff (fun a => by simp) (fun a => by simp) fun a => by simp
  have PD := pieces_div H s0 sϱ
  let X : Option J → Set E := fun i => i.elim (⋃ i, pieceSet e T 𝒦 u c N d s ϱ i) fun j => Con (c j) (N j) (Shell (d j) 0 (T j) 0 (s j))
  have D : ∀ i, CDiv (newPos u c N d s ϱ r) (NewSimplices e o oi T 𝒦 r i) (X i) := by
    rintro (_ | j)
    · exact (PD.edge r0).rename (fun a b q => Sum.inl_injective (Sum.inr_injective q)) fun i => rfl
    · refine (cdiv_of (thin_division (H.body j) (s0 j) (outer_of_edge (H.body j) (s0 j) (sϱ j) r0)) ?_ (H.ni j) (H.gc j) (H.gn j)).rename (thinNames_inj oi j) (newPos_thin H r0 j)
      have := (caps j ∅).2 (empty_faces (H.body j)); rwa [image_empty] at this
  have zero : ∀ i j, ∃ w, Cw (NewSimplices e o oi T 𝒦 r i) w ∧ Cw (NewSimplices e o oi T 𝒦 r j) w ∧ (0 : E) = ∑ a, w a • newPos u c N d s ϱ r a := fun i j => ⟨_, cw_zero (D i).empty, cw_zero (D j).empty, by simp⟩
  -- the pieces meet the thin collars in the level 1 + s only
  have key : ∀ j, ∀ x ∈ X none, x ∈ X (some j) → ∃ w, Cw (NewSimplices e o oi T 𝒦 r none) w ∧ Cw (NewSimplices e o oi T 𝒦 r (some j)) w ∧ x = ∑ a, w a • newPos u c N d s ϱ r a := by
    intro j x h1 h2
    obtain ⟨t', ht', m'⟩ := thin_cell H s0 sϱ h2
    obtain ⟨i, h1⟩ := Set.mem_iUnion.1 h1
    rcases i with _ | i
    · obtain ⟨w, hw, rfl⟩ := h1
      obtain ⟨-, -, -, -, q⟩ := H.old_cell hw ht' m'
      rcases con_meet H q h2 with q | ⟨t, t0, z, hz, hz', q⟩
      · rw [q]; exact zero _ _
      · obtain ⟨ζ, -, -, -, a1, -, -, a4⟩ := shell_meet (H.body j) hz hz'
        linarith [sϱ j]
    · by_cases ij : i = j
      · subst ij
        rcases con_meet H h1 h2 with q | ⟨t, t0, z, hz, hz', rfl⟩
        · rw [q]; exact zero _ _
        · obtain ⟨ζ, z0, z1, rfl, a1, -, -, a4⟩ := shell_meet (H.body i) hz hz'
          obtain ⟨β, hβ, eβ⟩ := low_point (H.body i) (s0 i) (sϱ i) r0 z0 z1 (le_antisymm a4 a1)
          have hb := cw_mul (t := t) (w := β) ⟨hβ.nn, hβ.tab⟩ t0
          let m : Low (V i) r → NewNames W V r := fun n => thinNames oi r i (.inr (.inl n))
          have mi : Function.Injective m := (thinNames_inj oi i).comp (Sum.inr_injective.comp Sum.inl_injective)
          refine ⟨Function.extend m (fun n => t * β n) 0, ⟨ext_nn mi hb.nn, ?_⟩, ⟨ext_nn mi hb.nn, _, (lows i _).2 hb.tab, ?_⟩, ?_⟩
          · refine ⟨((supp fun n => t * β n).image Subtype.val).image (extL (outerNames_inj oi i)), ?_, ?_⟩
            · have E1 := edge_ext (outerNames_inj oi i) (mono i) hb.tab
              exact ⟨Set.mem_iUnion.2 ⟨some i, E1.1⟩, E1.2⟩
            · rw [ext_supp mi, image_image, image_image]; rfl
          · rw [ext_supp mi, image_image]; rfl
          · rw [ext_sum mi, eβ]
            have : ∀ n, newPos u c N d s ϱ r (m n) = c i + N i (place (level (d i) 0 (s i) (ϱ i)) n.1) := fun n => newPos_thin H r0 i (.inr (.inl n))
            simp only [this, mul_smul, ← smul_sum]; rw [sum_chart, hβ.one, one_smul]
      · obtain ⟨t, ht, m⟩ := piece_cell H s0 sϱ h1
        rw [H.apart ij ht ht' m m']; exact zero _ _
  have U : CDiv (newPos u c N d s ϱ r) (⋃ i, NewSimplices e o oi T 𝒦 r i) (⋃ i, X i) := by
    refine CDiv.union D ?_
    rintro (_ | i) (_ | j) ij x h1 h2
    · exact absurd rfl ij
    · exact key j x h1 h2
    · obtain ⟨w, a, b, q⟩ := key i x h2 h1; exact ⟨w, b, a, q⟩
    · obtain ⟨t, ht, m⟩ := thin_cell H s0 sϱ h1
      obtain ⟨t', ht', m'⟩ := thin_cell H s0 sϱ h2
      rw [H.apart (fun q => ij (congrArg some q)) ht ht' m m']; exact zero _ _
  let R : J → Finset (NewNames W V r) := fun j => univ.image (capNames W V r j)
  have hR : ∀ j, (R j : Set (NewNames W V r)) = Set.range (capNames W V r j) := fun j => by simp [R]
  have pcap : ∀ j a, newPos u c N d s ϱ r (capNames W V r j a) = c j + N j (d j a) := fun j a => rfl
  have cap_con : ∀ j x, x ∈ cone (newPos u c N d s ϱ r) (R j : Set _) → x ∈ Con (c j) (N j) (convexHull ℝ (Set.range (d j))) := fun j x hx => by rw [hR] at hx; exact H.hull_con (pcap j) hx
  have con_cap : ∀ j x, x ∈ Con (c j) (N j) (convexHull ℝ (Set.range (d j))) → x ∈ cone (newPos u c N d s ϱ r) (R j : Set _) := fun j x hx => by rw [hR]; exact H.con_hull (pcap j) hx
  -- which sets of vertices of K_j are in the table
  have tab : ∀ j, ∀ A : Finset (V j), A.image (capNames W V r j) ∈ ⋃ i, NewSimplices e o oi T 𝒦 r i ↔ A ∈ faces (T j) := fun j A => by
    constructor
    · intro hA
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hA
      have em : (∀ a ∈ A, False) → A ∈ faces (T j) := fun q => by rw [eq_empty_of_forall_notMem q]; exact empty_faces (H.body j)
      rcases i with _ | i
      · obtain ⟨τ, -, q⟩ := hi
        refine em fun a ha => ?_
        have : capNames W V r j a ∈ A.image (capNames W V r j) := mem_image_of_mem _ ha
        rw [q] at this; obtain ⟨n, -, q⟩ := mem_image.1 this; exact absurd q Sum.inr_ne_inl
      · obtain ⟨τ, hτ, q⟩ := hi
        by_cases ij : i = j
        · subst ij
          have : τ = A.image Sum.inl := by
            apply image_injective (thinNames_inj oi i)
            rw [← q, image_image]; rfl
          exact (caps i A).1 (this ▸ hτ)
        · refine em fun a ha => ?_
          have : capNames W V r j a ∈ A.image (capNames W V r j) := mem_image_of_mem _ ha
          rw [q] at this; obtain ⟨n, -, q⟩ := mem_image.1 this
          rcases n with b | n | B
          · exact ij (congrArg Sigma.fst (Sum.inl_injective q))
          · exact absurd q Sum.inr_ne_inl
          · exact absurd q Sum.inr_ne_inl
    · intro hA
      exact Set.mem_iUnion.2 ⟨some j, _, (caps j A).2 hA, by rw [image_image]; rfl⟩
  have full : ∀ j, univ ∉ faces (T j) := fun j ⟨B, hB, sub⟩ => by
    have z0 : (0 : F j) ∈ convexHull ℝ (Set.range (d j)) := ((H.body j).hull 0).2 fun B _ => by simp
    obtain ⟨l, l0, l1, q⟩ := (hull_iff _).1 z0
    have := congrArg (h j B) q
    rw [map_zero, map_sum, sum_congr rfl fun a _ => by rw [map_smul, show h j B (d j a) = 1 by have := ((H.body j).form B hB a).2.2 (sub (mem_univ a)); rwa [sub_zero] at this, smul_eq_mul, mul_one], l1] at this
    exact zero_ne_one this
  have F := fan_of (v := newPos u c N d s ϱ r) (𝒮 := ⋃ i, NewSimplices e o oi T 𝒦 r i) (R := R) U.empty U.down U.inj ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_, fun σ hσ => cw_li U.down U.inj hσ⟩
    convert F using 1
    unfold NewTable; congr 1; ext t
    exact exists_congr fun j => by rw [hR]; rfl
  · -- the cones cover the space
    intro x
    have big : ∀ j t, IsCell e o T j t → x ∈ cone u t → (∃ j, x ∈ cone (newPos u c N d s ϱ r) (R j : Set _)) ∨ ∃ i, x ∈ X i := fun j t ht hx => by
      rcases cell_con H ht hx with rfl | ⟨t, t0, z, hz, rfl⟩
      · exact .inr ⟨some j, .inl rfl⟩
      · obtain ⟨ζ, z0, z1, -, z3, rfl⟩ := shell_of (H.body j) hz
        by_cases q : ∑ a, ζ a ≤ 1
        · exact .inl ⟨j, con_cap j _ (.inr ⟨t, t0, _, ((H.body j).hull _).2 fun B hB => by rw [add_sub_cancel_left]; exact (h_le (H.body j) hB z0).trans q, rfl⟩)⟩
        · by_cases q' : ∑ a, ζ a ≤ 1 + s j
          · exact .inr ⟨some j, .inr ⟨t, t0, _, ⟨ζ, z0, z1, by linarith, q', rfl⟩, rfl⟩⟩
          · exact .inr ⟨none, Set.mem_iUnion.2 ⟨some j, .inr ⟨t, t0, _, ⟨ζ, z0, z1, by linarith, z3, rfl⟩, rfl⟩⟩⟩
    have all : (∃ j, x ∈ cone (newPos u c N d s ϱ r) (R j : Set _)) ∨ ∃ i, x ∈ X i := by
      obtain ⟨t, ht, hx⟩ := H.fan.cover x
      obtain ⟨t', ht', sub, sp⟩ := H.fan.top t ht
      have hx : x ∈ cone u t' := by obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx; exact mem_cone_of w0 fun i hi => sub (w1 i hi)
      by_cases k : ∃ j, IsCell e o T j t'
      · obtain ⟨j, k⟩ := k; exact big j t' k hx
      · push Not at k
        obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
        exact .inr ⟨none, Set.mem_iUnion.2 ⟨none, w, ⟨w0, t', ht', w1, H.clean ht' sp k⟩, rfl⟩⟩
    exact all.imp id fun ⟨i, hi⟩ => (U.fill x).1 (Set.mem_iUnion.2 ⟨i, hi⟩)
  · -- the simplicial cones meet the cone over K_j in its boundary
    intro j w hw hx
    have h0 : ∑ i, w i • newPos u c N d s ϱ r i = 0 → supp w ⊆ R j := fun q => by
      rw [U.inj w _ hw (cw_zero U.empty) (by rw [q]; simp), supp_zero]; exact empty_subset _
    have hx := cap_con j _ hx
    have cx : ∑ i, w i • newPos u c N d s ϱ r i ∈ cone u (Set.range (e j)) := H.con_hull (H.inner j) hx
    have hx := con_mono (fun z hz => hull_shell (H.body j) hz) hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw.tab
    have mx := ((D i).fill _).2 ⟨w, ⟨hw.nn, hi⟩, rfl⟩
    rcases i with _ | i
    · obtain ⟨i, mx⟩ := Set.mem_iUnion.1 mx
      rcases i with _ | i
      · obtain ⟨w', hw', q⟩ := mx
        rw [q] at cx
        obtain ⟨-, -, -, -, k⟩ := H.old_cell hw' (.inl rfl) cx
        rw [← q] at k
        rcases con_meet H k hx with q | ⟨t, t0, z, hz, hz', q⟩
        · exact h0 q
        · obtain ⟨ζ, -, -, -, a1, -, -, a4⟩ := shell_meet (H.body j) hz hz'
          linarith [H.pos j]
      · by_cases ij : i = j
        · subst ij
          rcases con_meet H mx hx with q | ⟨t, t0, z, hz, hz', q⟩
          · exact h0 q
          · obtain ⟨ζ, -, -, -, a1, -, -, a4⟩ := shell_meet (H.body i) hz hz'
            linarith [s0 i]
        · obtain ⟨t, ht, m⟩ := piece_cell H s0 sϱ mx
          exact h0 (H.apart ij ht (.inl rfl) m cx)
    · by_cases ij : i = j
      · subst ij
        rcases con_meet H mx hx with q | ⟨t, t0, z, hz, hz', q⟩
        · exact h0 q
        · obtain ⟨ζ, z0, z1, rfl, a1, -, -, a4⟩ := shell_meet (H.body i) hz hz'
          have one : ∑ a, ζ a = 1 := by linarith
          have hb := cw_mul (𝒯 := faces (T i)) (t := t) (w := ζ) ⟨z0, z1⟩ t0
          have : w = Function.extend (capNames W V r i) (fun a => t * ζ a) 0 := by
            refine U.inj _ _ hw ⟨ext_nn (capNames_inj i) hb.nn, ?_⟩ ?_
            · rw [ext_supp (capNames_inj i)]; exact (tab i _).2 hb.tab
            · rw [q, ext_sum (capNames_inj i)]; simp only [pcap, mul_smul, ← smul_sum]; rw [sum_chart, one, one_smul, phi_eq]
          rw [this, ext_supp (capNames_inj i)]; exact image_subset_image (subset_univ _)
      · obtain ⟨t, ht, m⟩ := thin_cell H s0 sϱ mx
        exact h0 (H.apart ij ht (.inl rfl) m cx)
  · -- the faces of K_j
    intro j σ hσ
    obtain ⟨A, -, rfl⟩ := subset_image_iff.1 hσ
    have mA : ∀ a, capNames W V r j a ∈ A.image (capNames W V r j) ↔ a ∈ A := fun a => (capNames_inj j).mem_finset_image
    rw [tab]
    constructor
    · intro hA
      refine ⟨?_, fun q => full j (image_injective (capNames_inj j) q ▸ hA)⟩
      obtain ⟨B, hB, sub⟩ := hA
      obtain ⟨l, hl⟩ := form_on (H.body j) hB A
      simp only [sub_zero] at hl
      have v : ∀ a, h j B (d j a) ≤ 1 ∧ (h j B (d j a) = 1 ↔ a ∈ B) := fun a => by have := (H.body j).form B hB a; rwa [sub_zero] at this
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ a, a ∉ B → 0 < M * (1 - h j B (d j a)) + l (d j a) := by
        have p : ∀ a, a ∉ B → 0 < 1 - h j B (d j a) := fun a ha => sub_pos.2 (lt_of_le_of_ne (v a).1 fun q => ha ((v a).2.1 q))
        refine ⟨∑ a, |l (d j a)| / |1 - h j B (d j a)| + 1, fun a ha => ?_⟩
        have k1 := single_le_sum (f := fun a => |l (d j a)| / |1 - h j B (d j a)|) (fun a _ => by positivity) (mem_univ a)
        have k2 := mul_le_mul_of_nonneg_right k1 (p a ha).le
        rw [abs_of_pos (p a ha), div_mul_cancel₀ _ (p a ha).ne'] at k2
        nlinarith [neg_abs_le (l (d j a)), p a ha]
      obtain ⟨φ, hφ⟩ := lift_form H j M (l - M • h j B)
      have val : ∀ a, φ (newPos u c N d s ϱ r (capNames W V r j a)) = M * (1 - h j B (d j a)) + l (d j a) := fun a => by
        rw [pcap, hφ]; simp; ring
      refine ⟨φ, fun i hi => ?_⟩
      obtain ⟨a, -, rfl⟩ := mem_image.1 hi
      rw [val, mA]
      by_cases aB : a ∈ B
      · rw [(v a).2.2 aB, hl a aB]; split_ifs with q <;> simp [q]
      · exact ⟨(hM a aB).le, fun q => absurd q (hM a aB).ne', fun q => absurd (sub q) aB⟩
    · rintro ⟨⟨φ, hφ⟩, ne⟩
      have k : ∀ a, 0 ≤ φ (c j) + (φ ∘ₗ N j) (d j a) ∧ (φ (c j) + (φ ∘ₗ N j) (d j a) = 0 ↔ a ∈ A) := fun a => by
        have := hφ _ (mem_image_of_mem _ (mem_univ a)); rw [mA, pcap, map_add] at this; exact this
      exact face_tri (H.body j) _ _ (fun a => (k a).1) (fun a => (k a).2.symm) fun q => ne (by rw [q])
  · intro j i hi
    obtain ⟨a, -, rfl⟩ := mem_image.1 hi
    obtain ⟨B, hB, ha⟩ := (H.body j).vert a
    have := (tab j {a}).2 ⟨B, hB, singleton_subset_iff.2 ha⟩
    rwa [image_singleton] at this
  · intro i j ij
    refine ⟨eq_empty_of_forall_notMem fun n hn => ?_, fun x h1 h2 => H.apart ij (.inl rfl) (.inl rfl) (H.con_hull (H.inner i) (cap_con i x h1)) (H.con_hull (H.inner j) (cap_con j x h2))⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hn
    obtain ⟨a, -, rfl⟩ := mem_image.1 h1
    obtain ⟨b, -, q⟩ := mem_image.1 h2
    exact ij (congrArg Sigma.fst (Sum.inl_injective q)).symm

end

end MarkedFacets.Remarks.Collar
