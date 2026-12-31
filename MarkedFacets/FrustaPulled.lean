/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.OuterFrusta
public import MarkedFacets.PullingByOrder

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, "Collars": the table of the outer frusta is the division by the order of the names

PRINTED (Section 10): "To divide polytopes or cones into simplices by an order of the vertices or rays means to pull the first vertex, and to do the same in the faces that do not contain it." PRINTED ("Collars"): "Divide the outer frusta into simplices by the order of the names".
The file `OuterFrusta` defines the table `Stair` by the diagonals of the sides. This file proves that this table is the one that the printed rule gives.

HAND PROOF. (1) Faces. The frustum over the triangle B has the vertices a, a' for a in B, where a - c = (1+ϱ₀)u_a and a' - c = (1+ϱ)u_a. Let f be an affine function that is ≥ 0 at these six points. From (1+ϱ)a + (1+ϱ₀)b' = (1+ϱ₀)a' + (1+ϱ)b it follows: if f is 0 at a and b', it is also 0 at a' and b. So the zeros of f are the points a, or the points a', or both, for a in a subset A of B. Conversely each such set is a face: take a form that is 0 at u_a for a in A and 1 for the other a in B, and add the form that is 0 on one of the two levels if only this level is wanted (`frusta_faces`). Two frusta meet in the part over B ∩ B', by the uniqueness of the coordinates in the faces of K (`frusta_complex`).
(2) The rule. Let σ be a simplex of the pulling with a and b', a ≠ b, among its names. At the first moment when one of them is pulled, the face contains a, b, a', b', and the pulled name is the first of the four. So the side over {a,b} has the diagonal {a,b'}. Conversely let σ satisfy the rule of the diagonals and lie in a face X with the first name m, say m = a. If a' and some b, b ≠ a, were in σ, then b or a' would be the first of the four names; but m = a is. So σ without a lies in the face of X without the lower level or in the face of X over A \ {a}. Both do not contain m, and the induction applies. The case m = a' is the same.

FIDELITY. `cell A b₁ b₂` has the names a (if b₁) and a' (if b₂) for a in A. `Frusta T` is the list of the frusta over the triangles T of K, `level p c s t` gives the positions, `Body3` are the standard facts on K (file `CollarRule`). `PolyFaces` and `Pulled` are the faces and the printed rule of the file `PullingByOrder`, and the order of the names is any linear order.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `frusta_pulled` WEAKER alone: that the sets divide the frusta is `pulling_polytopes`, applied to its first part. `frusta_faces` is a step and no printed statement.
-/

open Finset

namespace MarkedFacets.Remarks.Collar

open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [LinearOrder V]

/-- the names over `A`, on the lower level if `b₁`, on the upper level if `b₂` -/
noncomputable def cell (A : Finset V) (b₁ b₂ : Prop) : Finset (Two V) := univ.filter fun w => (∃ a ∈ A, w = inn a ∧ b₁) ∨ ∃ a ∈ A, w = out a ∧ b₂

theorem inn_cell {A : Finset V} {b₁ b₂ : Prop} {a : V} : inn a ∈ cell A b₁ b₂ ↔ a ∈ A ∧ b₁ := by
  rw [cell, mem_filter]
  constructor
  · rintro ⟨-, ⟨b, hb, e, h⟩ | ⟨b, hb, e, h⟩⟩
    exacts [⟨inn_inj.1 e ▸ hb, h⟩, absurd e (inn_out _ _)]
  · rintro ⟨h, k⟩; exact ⟨mem_univ _, .inl ⟨a, h, rfl, k⟩⟩

theorem out_cell {A : Finset V} {b₁ b₂ : Prop} {a : V} : out a ∈ cell A b₁ b₂ ↔ a ∈ A ∧ b₂ := by
  rw [cell, mem_filter]
  constructor
  · rintro ⟨-, ⟨b, hb, e, h⟩ | ⟨b, hb, e, h⟩⟩
    exacts [absurd e.symm (inn_out _ _), ⟨out_inj.1 e ▸ hb, h⟩]
  · rintro ⟨h, k⟩; exact ⟨mem_univ _, .inr ⟨a, h, rfl, k⟩⟩

theorem two_ext {X Y : Finset (Two V)} (h : ∀ a, inn a ∈ X ↔ inn a ∈ Y) (h' : ∀ a, out a ∈ X ↔ out a ∈ Y) : X = Y := by
  ext w; rcases two_cases w with ⟨a, rfl⟩ | ⟨a, rfl⟩
  exacts [h a, h' a]

theorem two_sub {X Y : Finset (Two V)} (h : ∀ a, inn a ∈ X → inn a ∈ Y) (h' : ∀ a, out a ∈ X → out a ∈ Y) : X ⊆ Y := by
  intro w; rcases two_cases w with ⟨a, rfl⟩ | ⟨a, rfl⟩
  exacts [h a, h' a]

/-- the list of all these sets over the faces `F` -/
def PrismFaces (F : Set (Finset V)) : Set (Finset (Two V)) := {X | ∃ A ∈ F, ∃ b₁ b₂ : Prop, X = cell A b₁ b₂}

section rule

variable [LinearOrder (Two V)] {F : Set (Finset V)}

theorem pull_first {X σ : Finset (Two V)} (h : Pull (PrismFaces F) X σ) : ∀ a b, a ≠ b → inn a ∈ σ → out b ∈ σ → First a b := by
  induction h with
  | nil _ => exact fun a b _ h => absurd h (notMem_empty _)
  | stay _ _ _ _ _ _ ih => exact ih
  | @add X G m σ hX hm mm s mG h ih =>
    intro a b ab ha hb
    have sX : insert m σ ⊆ X := insert_subset hm (h.sub.trans s)
    obtain ⟨A, -, b₁, b₂, rfl⟩ := hX
    have h1 := inn_cell.1 (sX ha); have h2 := out_cell.1 (sX hb)
    have k1 := mm _ (inn_cell.2 h1); have k2 := mm _ (out_cell.2 h2)
    have k3 := mm _ (inn_cell.2 ⟨h2.1, h1.2⟩); have k4 := mm _ (out_cell.2 ⟨h1.1, h2.2⟩)
    rcases mem_insert.1 ha with q | q
    · rw [← q] at k2 k3 k4
      exact .inl ⟨lt_of_le_of_ne k3 fun k => ab (inn_inj.1 k), lt_of_le_of_ne k4 (inn_out _ _), lt_of_le_of_ne k2 (inn_out _ _)⟩
    · rcases mem_insert.1 hb with q' | q'
      · rw [← q'] at k1 k3 k4
        exact .inr ⟨lt_of_le_of_ne k1 (inn_out _ _).symm, lt_of_le_of_ne k3 (inn_out _ _).symm, lt_of_le_of_ne k4 fun k => ab (out_inj.1 k).symm⟩
      · exact ih a b ab q q'

theorem pull_of_stair (dn : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F) : ∀ n : ℕ, ∀ X ∈ PrismFaces F, X.card = n → ∀ σ ⊆ X, (∀ a b, a ≠ b → inn a ∈ σ → out b ∈ σ → First a b) → Pull (PrismFaces F) X σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX card σ sX fi
    rcases X.eq_empty_or_nonempty with z | z
    · have e : σ = ∅ := subset_empty.1 (by rw [← z]; exact sX)
      rw [e]; exact .nil hX
    obtain ⟨m, hm, mm⟩ := X.exists_min_image id z
    have go : ∀ G ∈ PrismFaces F, G ⊆ X → m ∉ G → σ.erase m ⊆ G → Pull (PrismFaces F) X σ := fun G hG s mG k => by
      have h := ih G.card (by rw [← card]; exact card_lt_card ⟨s, fun q => mG (q hm)⟩) G hG rfl (σ.erase m) k fun a b ab ha hb => fi a b ab (mem_of_mem_erase ha) (mem_of_mem_erase hb)
      by_cases q : m ∈ σ
      · rw [← insert_erase q]; exact .add hX hm mm s mG h
      · rw [erase_eq_of_notMem q] at h; exact .stay hX hm mm s mG h
    obtain ⟨A, hA, b₁, b₂, rfl⟩ := id hX
    rcases two_cases m with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · by_cases q : out a ∈ σ
      · refine go (cell A False b₂) ⟨A, hA, _, _, rfl⟩ (two_sub (fun b h => (inn_cell.1 h).2.elim) fun b h => out_cell.2 (out_cell.1 h)) (fun h => (inn_cell.1 h).2) (two_sub (fun b h => ?_) fun b h => out_cell.2 (out_cell.1 (sX (mem_of_mem_erase h))))
        have h' := mem_of_mem_erase h
        have ba : b ≠ a := fun k => ne_of_mem_erase h (by rw [k])
        rcases fi b a ba h' q with k | k
        · exact absurd k.1 (not_lt.2 (mm _ (sX h')))
        · exact absurd k.2.1 (not_lt.2 (mm _ (sX q)))
      · refine go (cell (A.erase a) b₁ b₂) ⟨_, dn A hA _ (erase_subset _ _), _, _, rfl⟩ (two_sub (fun b h => inn_cell.2 ⟨mem_of_mem_erase (inn_cell.1 h).1, (inn_cell.1 h).2⟩) fun b h => out_cell.2 ⟨mem_of_mem_erase (out_cell.1 h).1, (out_cell.1 h).2⟩)
          (fun h => notMem_erase a A (inn_cell.1 h).1) (two_sub (fun b h => ?_) fun b h => ?_)
        · have k := inn_cell.1 (sX (mem_of_mem_erase h))
          exact inn_cell.2 ⟨mem_erase.2 ⟨fun k => ne_of_mem_erase h (by rw [k]), k.1⟩, k.2⟩
        · have k := out_cell.1 (sX (mem_of_mem_erase h))
          exact out_cell.2 ⟨mem_erase.2 ⟨fun k => q (k ▸ mem_of_mem_erase h), k.1⟩, k.2⟩
    · by_cases q : inn a ∈ σ
      · refine go (cell A b₁ False) ⟨A, hA, _, _, rfl⟩ (two_sub (fun b h => inn_cell.2 (inn_cell.1 h)) fun b h => (out_cell.1 h).2.elim) (fun h => (out_cell.1 h).2) (two_sub (fun b h => inn_cell.2 (inn_cell.1 (sX (mem_of_mem_erase h)))) fun b h => ?_)
        have h' := mem_of_mem_erase h
        have ba : a ≠ b := fun k => ne_of_mem_erase h (by rw [k])
        rcases fi a b ba q h' with k | k
        · exact absurd k.2.1 (not_lt.2 (mm _ (sX q)))
        · exact absurd k.2.2 (not_lt.2 (mm _ (sX h')))
      · refine go (cell (A.erase a) b₁ b₂) ⟨_, dn A hA _ (erase_subset _ _), _, _, rfl⟩ (two_sub (fun b h => inn_cell.2 ⟨mem_of_mem_erase (inn_cell.1 h).1, (inn_cell.1 h).2⟩) fun b h => out_cell.2 ⟨mem_of_mem_erase (out_cell.1 h).1, (out_cell.1 h).2⟩)
          (fun h => notMem_erase a A (out_cell.1 h).1) (two_sub (fun b h => ?_) fun b h => ?_)
        · have k := inn_cell.1 (sX (mem_of_mem_erase h))
          exact inn_cell.2 ⟨mem_erase.2 ⟨fun k => q (k ▸ mem_of_mem_erase h), k.1⟩, k.2⟩
        · have k := out_cell.1 (sX (mem_of_mem_erase h))
          exact out_cell.2 ⟨mem_erase.2 ⟨fun k => ne_of_mem_erase h (by rw [k]), k.1⟩, k.2⟩

/-- the rule of the diagonals is the rule of pulling, for the list of the prism faces -/
theorem stair_pulled (dn : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F) : Pulled (PrismFaces F) = Stair F := by
  ext σ; constructor
  · rintro ⟨X, h⟩
    obtain ⟨A, hA, b₁, b₂, rfl⟩ := id h.mem
    refine ⟨dn A hA _ fun a ha => ?_, pull_first h⟩
    rcases mem_under.1 ha with k | k
    exacts [(inn_cell.1 (h.sub k)).1, (out_cell.1 (h.sub k)).1]
  · rintro ⟨h, k⟩
    exact ⟨_, pull_of_stair dn _ (cell (under σ) True True) ⟨_, h, _, _, rfl⟩ rfl σ (two_sub (fun a ha => inn_cell.2 ⟨mem_under.2 (.inl ha), trivial⟩) fun a ha => out_cell.2 ⟨mem_under.2 (.inr ha), trivial⟩) k⟩

end rule

section geometry

variable [LinearOrder (Two V)] {E : Type} [AddCommGroup E] [Module ℝ E] {p : V → E} {c : E} {T : Set (Finset V)} {h : Finset V → E →ₗ[ℝ] ℝ} {s t : ℝ}

/-- the outer frusta, one over each triangle of `K` -/
def Frusta (T : Set (Finset V)) : Set (Finset (Two V)) := {X | ∃ B ∈ T, X = cell B True True}

theorem level_inn (a : V) : level p c s t (inn a) = c + (1 + s) • (p a - c) := rfl
theorem level_out (a : V) : level p c s t (out a) = c + (1 + t) • (p a - c) := rfl

/-- two frusta meet exactly in a common face -/
theorem frusta_complex (K : Body3 p c T h) (hs : 0 < 1 + s) (st : s < t) : IsComplex (level p c s t) (Frusta T) := by
  have ht : 0 < 1 + t := by linarith
  rintro _ ⟨B, hB, rfl⟩ _ ⟨D, hD, rfl⟩
  refine ⟨⟨inter_subset_left, h B - h D, h B c - h D c, fun w hw => ?_⟩, ?_⟩
  · have key : ∀ a ∈ B, ∀ l : ℝ, 0 < l → h B c - h D c ≤ (h B - h D) (c + l • (p a - c)) ∧ ((h B - h D) (c + l • (p a - c)) = h B c - h D c ↔ a ∈ D) := fun a ha l l0 => by
      have e : (h B - h D) (c + l • (p a - c)) = h B c - h D c + l * (1 - h D (p a - c)) := by
        rw [LinearMap.sub_apply, map_add, map_add, map_smul, map_smul, (K.form B hB a).2.2 ha, smul_eq_mul, smul_eq_mul]; ring
      rw [e]
      have k := (K.form D hD a).1
      refine ⟨by nlinarith, ⟨fun q => (K.form D hD a).2.1 ?_, fun q => by rw [(K.form D hD a).2.2 q]; ring⟩⟩
      have : l * (1 - h D (p a - c)) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left l0.ne']
    rcases two_cases w with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have ha := (inn_cell.1 hw).1
      rw [level_inn, mem_inter, inn_cell, inn_cell]
      have := key a ha _ hs; exact ⟨this.1, this.2.trans ⟨fun q => ⟨⟨ha, trivial⟩, q, trivial⟩, fun q => q.2.1⟩⟩
    · have ha := (out_cell.1 hw).1
      rw [level_out, mem_inter, out_cell, out_cell]
      have := key a ha _ ht; exact ⟨this.1, this.2.trans ⟨fun q => ⟨⟨ha, trivial⟩, q, trivial⟩, fun q => q.2.1⟩⟩
  · rintro x ⟨hx, hx'⟩
    rw [hull_part] at hx hx' ⊢
    obtain ⟨w, w0, w1, ws, e⟩ := hx
    obtain ⟨w', w0', w1', ws', e'⟩ := hx'
    have un : ∀ {w : Two V → ℝ} {B : Finset V}, (∀ i, w i ≠ 0 → i ∈ cell B True True) → under (supp w) ⊆ B := fun ws a ha => by
      rcases mem_under.1 ha with k | k
      exacts [(inn_cell.1 (ws _ (mem_supp.1 k))).1, (out_cell.1 (ws _ (mem_supp.1 k))).1]
    have z0 : ∀ {w : Two V → ℝ}, (∀ i, 0 ≤ w i) → ∀ a, 0 ≤ mixz s t w a := fun w0 a => add_nonneg (mul_nonneg hs.le (w0 _)) (mul_nonneg ht.le (w0 _))
    have q := e.symm.trans e'
    rw [level_phi w1, level_phi w1'] at q
    have q := phi_inj K (z0 w0) (z0 w0') (by rw [mixz_supp hs ht w0]; exact ⟨B, hB, un ws⟩) (by rw [mixz_supp hs ht w0']; exact ⟨D, hD, un ws'⟩) (add_left_cancel q)
    have u : under (supp w) = under (supp w') := by rw [← mixz_supp hs ht w0, q, mixz_supp hs ht w0']
    refine ⟨w, w0, w1, fun i hi => mem_inter.2 ⟨ws i hi, ?_⟩, e⟩
    rcases two_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact inn_cell.2 ⟨un ws' (u ▸ mem_under.2 (.inl (mem_supp.2 hi))), trivial⟩
    · exact out_cell.2 ⟨un ws' (u ▸ mem_under.2 (.inr (mem_supp.2 hi))), trivial⟩

/-- the forms on a triangle of `K` -/
theorem form_on (K : Body3 p c T h) {B : Finset V} (hB : B ∈ T) (A : Finset V) : ∃ l : E →ₗ[ℝ] ℝ, ∀ a ∈ B, l (p a - c) = if a ∈ A then 0 else 1 := by
  have li : LinearIndependent ℝ fun a : B => p a - c := Fintype.linearIndependent_iff.2 fun w hw i => by
    have w0 : ∑ i, w i = 0 := by
      have := congrArg (h B) hw
      rw [map_sum, map_zero] at this
      rw [← this]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, (K.form B hB a).2.2 a.2, smul_eq_mul, mul_one]
    refine affineIndependent_iff.1 (K.tri B hB) univ w w0 ?_ i (mem_univ i)
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, w0, zero_smul, sub_zero] at hw; exact hw
  obtain ⟨l, hl⟩ : ∃ l : E →ₗ[ℝ] ℝ, ∀ a : B, l (p a - c) = if (a : V) ∈ A then 0 else 1 := by
    obtain ⟨l, hl⟩ := ((Module.Basis.span li).constr ℝ fun a : B => if (a : V) ∈ A then (0 : ℝ) else 1).exists_extend
    refine ⟨l, fun a => ?_⟩
    have e := congrArg (fun f => f (Module.Basis.span li a)) hl
    simp only [Module.Basis.constr_basis] at e
    rw [← e, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  exact ⟨l, fun a ha => hl ⟨a, ha⟩⟩

/-- **The faces of the outer frusta**: over each face of `K` the lower part, the upper part, or both. -/
theorem frusta_faces (K : Body3 p c T h) (hs : 0 < 1 + s) (st : s < t) : PolyFaces (level p c s t) (Frusta T) = PrismFaces (faces T) := by
  have ht : 0 < 1 + t := by linarith
  ext G; constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, sG, l, k, hl⟩
    have lo : ∀ {a}, a ∈ B → k ≤ l (level p c s t (inn a)) ∧ (l (level p c s t (inn a)) = k ↔ inn a ∈ G) := fun ha => hl _ (inn_cell.2 ⟨ha, trivial⟩)
    have up : ∀ {a}, a ∈ B → k ≤ l (level p c s t (out a)) ∧ (l (level p c s t (out a)) = k ↔ out a ∈ G) := fun ha => hl _ (out_cell.2 ⟨ha, trivial⟩)
    have iB : ∀ {a}, inn a ∈ G → a ∈ B := fun ha => (inn_cell.1 (sG ha)).1
    have oB : ∀ {a}, out a ∈ G → a ∈ B := fun ha => (out_cell.1 (sG ha)).1
    -- if a and b' are zeros, then a' and b are zeros
    have cross : ∀ {a b}, inn a ∈ G → out b ∈ G → out a ∈ G ∧ inn b ∈ G := fun {a b} ha hb => by
      have e : (1 + t) • level p c s t (inn a) + (1 + s) • level p c s t (out b) = (1 + s) • level p c s t (out a) + (1 + t) • level p c s t (inn b) := by
        rw [level_inn, level_out, level_inn, level_out]; module
      have e := congrArg l e
      simp only [map_add, map_smul, smul_eq_mul] at e
      rw [(lo (iB ha)).2.2 ha, (up (oB hb)).2.2 hb] at e
      have h1 := (up (iB ha)).1; have h2 := (lo (oB hb)).1
      exact ⟨(up (iB ha)).2.1 (by nlinarith), (lo (oB hb)).2.1 (by nlinarith)⟩
    refine ⟨under G, ⟨B, hB, fun a ha => (mem_under.1 ha).elim iB oB⟩, ∃ a, inn a ∈ G, ∃ a, out a ∈ G, two_ext (fun a => ?_) fun a => ?_⟩
    · rw [inn_cell, mem_under]
      exact ⟨fun q => ⟨.inl q, a, q⟩, fun ⟨q, b, hb⟩ => q.elim id fun q => (cross hb q).2⟩
    · rw [out_cell, mem_under]
      exact ⟨fun q => ⟨.inr q, a, q⟩, fun ⟨q, b, hb⟩ => q.elim (fun q => (cross q hb).1) id⟩
  · rintro ⟨A, ⟨B, hB, AB⟩, b₁, b₂, rfl⟩
    obtain ⟨l, hl⟩ := form_on K hB A
    have d : 0 < t - s := by linarith
    refine ⟨_, ⟨B, hB, rfl⟩, two_sub (fun a q => inn_cell.2 ⟨AB (inn_cell.1 q).1, trivial⟩) fun a q => out_cell.2 ⟨AB (out_cell.1 q).1, trivial⟩, ?_⟩
    -- the form of A, and the forms of the two levels
    let u : ℝ := if b₂ then 0 else 1
    let v : ℝ := if b₁ then 0 else 1
    have u0 : 0 ≤ u := by simp only [u]; split_ifs <;> norm_num
    have v0 : 0 ≤ v := by simp only [v]; split_ifs <;> norm_num
    have u1 : u = 0 ↔ b₂ := by simp only [u]; split_ifs with q <;> simp [q]
    have v1 : v = 0 ↔ b₁ := by simp only [v]; split_ifs with q <;> simp [q]
    refine ⟨l + (u - v) • h B, l c + (u - v) * h B c + u * (1 + s) - v * (1 + t), fun w hw => ?_⟩
    have key : ∀ a ∈ B, ∀ m : ℝ, (l + (u - v) • h B) (c + m • (p a - c)) = l c + (u - v) * h B c + m * ((if a ∈ A then 0 else 1) + (u - v)) := fun a ha m => by
      rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add, map_smul, map_smul, hl a ha, (K.form B hB a).2.2 ha]; simp only [smul_eq_mul]; ring
    rcases two_cases w with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have ha := (inn_cell.1 hw).1
      rw [level_inn, key a ha, inn_cell, ← v1]
      by_cases q : a ∈ A
      · rw [ite_eq_left q]
        refine ⟨by nlinarith, fun k => ⟨q, ?_⟩, fun k => by rw [k.2]; ring⟩
        have : (t - s) * v = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left d.ne'
      · rw [ite_eq_right q]
        have := mul_nonneg d.le v0
        exact ⟨by nlinarith, fun k => by exfalso; nlinarith, fun k => absurd k.1 q⟩
    · have ha := (out_cell.1 hw).1
      rw [level_out, key a ha, out_cell, ← u1]
      have := mul_nonneg d.le u0
      by_cases q : a ∈ A
      · rw [ite_eq_left q]
        refine ⟨by nlinarith, fun k => ⟨q, ?_⟩, fun k => by rw [k.2]; ring⟩
        have : (t - s) * u = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left d.ne'
      · rw [ite_eq_right q]
        exact ⟨by nlinarith, fun k => by exfalso; nlinarith, fun k => absurd k.1 q⟩

/-- **"Divide the outer frusta into simplices by the order of the names"**: the frusta meet in common faces, and the table `Stair` of the file `OuterFrusta` is the division by the printed rule: pull the first name, and do the same in the faces that do not contain it. -/
theorem frusta_pulled (K : Body3 p c T h) (hs : 0 < 1 + s) (st : s < t) :
    IsComplex (level p c s t) (Frusta T) ∧ Pulled (PolyFaces (level p c s t) (Frusta T)) = Stair (faces T) :=
  ⟨frusta_complex K hs st, by rw [frusta_faces K hs st]; exact stair_pulled fun _ ⟨B, hB, k⟩ _ k' => ⟨B, hB, k'.trans k⟩⟩

end geometry

end MarkedFacets.Remarks.Collar
