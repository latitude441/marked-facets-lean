/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution
public import MarkedFacets.StarBoxes
public import MarkedFacets.NewFanTable
public import MarkedFacets.CollarSecant

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Part (2) of the proof of (*) in Section 10: a first family of fans

Main theorems: `Fans.first_fans` (from the boxes and the homeomorphisms of part (1)) and `Fans.start_fans` (from the homotopy alone, parts (1) and (2) together).
The step `Fans.const_fan` gives the constant fan with its small cones. Part (1) is `Boxes.boxes` in `StarBoxes.lean`.

HAND PROOF.
(a) Rays. Take finitely many linear forms with the common zero 0 only. A cell is the set of points on which no form changes its sign. Each point `x` is a sum of rays of its cell, by induction on the number of forms that are not 0 at `x`: if `x` is not on a ray, there is `y`, not a multiple of `x`, on which the forms that are 0 at `x` are 0. Let `a < b` be the least and the greatest quotient `l(y)/l(x)`. Then `b x - y` and `y - a x` are in the cell of `x`, more forms are 0 at them, and `x` is a positive multiple of their sum. A ray is determined by the signs of the forms, so there are finitely many rays.
(b) Pulling. Two cells meet in a face of each: the sum of the forms (with signs) that separate them is non-negative on the one cell and is 0 exactly on the common part. So the cells are a fan, and the pulling by an order of the rays divides them into simplicial cones without new rays. Each simplicial cone is in one cell.
(c) Trace. Use the forms of all facets of the cones over the doubled boxes, and the forms of the hyperplanes through the centre of a doubled box and the faces of its chosen triangles. The simplicial cones on which, for each box, some facet form is at most 0, divide the closed complement of the open cones over the doubled boxes; the edgewise subdivision divides the same set. If a point of such a cone is on the boundary of a doubled box, then its generators are there too, because no form changes its sign on a cell. For the same reason all generators are over one chosen triangle. So the boundary of the doubled box is divided, and the division refines the chosen triangles.
(d) Inside. In the coordinates of the vertices of the triangle a point of the cone over the doubled box has a height `τ` and coefficients `ζ` with `Σ ζ ≤ 2 r τ`. If `Σ ζ ≤ r τ`, it is in a cone from the centre. If not, it is in the collar between the two boxes, and the rule for collars (each side from the first vertex of its edge, each frustum from its mean) divides the collar; this is the coordinate form of the rule, `table_inj` and `table_cov`. The two parts agree on `Σ ζ = r τ`, where the triangles are not divided. A point of two cones over doubled boxes is 0. So the parts fit together to a complete simplicial fan.
(e) Family. The generators outside are bounded, and the cones outside satisfy the condition of Step 10.f for a fine subdivision (`small_cones`). The generators inside are finitely many fixed vectors that do not depend on the subdivision. In the cones over the doubled boxes `Υ_y` is linear. So Step 10.f (`secant`) gives the map `g_y`, linear on the cones and equal to `Υ_y` on the rays, and the images of the cones are a complete fan with the same table. On a cone in the cone over a doubled box `g_y` and `Υ_y` are linear and agree on the generators, so they are equal.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `const_fan`, `first_fans`, `start_fans` SAME.
-/

namespace MarkedFacets.Remarks.Collar

open Finset

open scoped Classical

set_option linter.unusedSectionVars false

/-! ### The cells of finitely many hyperplanes -/

section arrangement

variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : Type} [Fintype Λ]

/-- `y` is in the closed cell of `x` for the hyperplanes `l i = 0`: no form changes its sign -/
def SameCell (l : Λ → E →ₗ[ℝ] ℝ) (x y : E) : Prop := ∀ i, (l i x = 0 → l i y = 0) ∧ (0 ≤ l i x → 0 ≤ l i y) ∧ (l i x ≤ 0 → l i y ≤ 0)

/-- a ray of the arrangement -/
def IsRay (l : Λ → E →ₗ[ℝ] ℝ) (u : E) : Prop := u ≠ 0 ∧ ∀ y, (∀ i, l i u = 0 → l i y = 0) → ∃ c : ℝ, y = c • u

variable {l : Λ → E →ₗ[ℝ] ℝ}

theorem SameCell.trans {x y z : E} (h : SameCell l x y) (h' : SameCell l y z) : SameCell l x z :=
  fun i => ⟨fun q => (h' i).1 ((h i).1 q), fun q => (h' i).2.1 ((h i).2.1 q), fun q => (h' i).2.2 ((h i).2.2 q)⟩

/-- **Each point is a sum of rays of its cell.** Hand proof: (a) of the first comment. -/
theorem ray_sum (ess : ∀ x, (∀ i, l i x = 0) → x = 0) : ∀ n : ℕ, ∀ x, (univ.filter fun i => l i x ≠ 0).card = n → x ∈ AddSubmonoid.closure {u | IsRay l u ∧ SameCell l x u} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn
  by_cases x0 : x = 0
  · rw [x0]; exact zero_mem _
  by_cases hr : IsRay l x
  · exact AddSubmonoid.subset_closure ⟨hr, fun i => ⟨id, id, id⟩⟩
  obtain ⟨y, hy, ny⟩ : ∃ y, (∀ i, l i x = 0 → l i y = 0) ∧ ∀ c : ℝ, y ≠ c • x := by
    by_contra q; push Not at q; exact hr ⟨x0, q⟩
  set T := univ.filter fun i => l i x ≠ 0 with hT
  have Tn : T.Nonempty := by
    by_contra q
    exact x0 (ess x fun i => by by_contra k; exact q ⟨i, by simp [hT, k]⟩)
  obtain ⟨i1, h1, m1⟩ := T.exists_min_image (fun i => l i y / l i x) Tn
  obtain ⟨i2, h2, m2⟩ := T.exists_max_image (fun i => l i y / l i x) Tn
  set a := l i1 y / l i1 x with ha
  set b := l i2 y / l i2 x with hb
  have nz : ∀ i ∈ T, l i x ≠ 0 := fun i hi => (mem_filter.1 hi).2
  have ry : ∀ i, l i y = l i y / l i x * l i x := fun i => by
    by_cases q : l i x = 0
    · rw [hy i q, q]; simp
    · rw [div_mul_cancel₀ _ q]
  have ab : a < b := by
    refine lt_of_le_of_ne (m1 i2 h2) fun q => ny a (sub_eq_zero.1 (ess _ fun i => ?_))
    rw [map_sub, map_smul, smul_eq_mul]
    by_cases k : l i x = 0
    · rw [hy i k, k]; simp
    · have hi : i ∈ T := by simp [hT, k]
      have : l i y / l i x = a := le_antisymm ((m2 i hi).trans q.ge) (m1 i hi)
      rw [ry i, this, sub_self]
  -- one step
  have step : ∀ (z : E) (c : Λ → ℝ), (∀ i, l i z = c i * l i x) → (∀ i ∈ T, 0 ≤ c i) → (∃ i ∈ T, c i = 0) → z ∈ AddSubmonoid.closure {u | IsRay l u ∧ SameCell l x u} := fun z c hz c0 ⟨k, hk, ck⟩ => by
    have sc : SameCell l x z := fun i => by
      rw [hz]
      by_cases q : l i x = 0
      · rw [q]; simp
      · have := c0 i (by simp [hT, q])
        exact ⟨fun h => by rw [h, mul_zero], fun h => mul_nonneg this h, fun h => mul_nonpos_of_nonneg_of_nonpos this h⟩
    refine AddSubmonoid.closure_mono (show {u | IsRay l u ∧ SameCell l z u} ⊆ {u | IsRay l u ∧ SameCell l x u} from fun u hu => ⟨hu.1, sc.trans hu.2⟩) (ih _ ?_ z rfl)
    rw [← hn]
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun h => ?_⟩
    · have := (mem_filter.1 hi).2
      rw [hz] at this
      exact mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul this⟩
    · have := (mem_filter.1 (h hk)).2
      rw [hz, ck, zero_mul] at this; exact this rfl
  have d0 : 0 < (b - a)⁻¹ := inv_pos.2 (by linarith)
  have e : x = (b - a)⁻¹ • (b • x - y) + (b - a)⁻¹ • (y - a • x) := by
    rw [← smul_add, show b • x - y + (y - a • x) = (b - a) • x by rw [sub_smul]; abel, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have p1 := step ((b - a)⁻¹ • (b • x - y)) (fun i => (b - a)⁻¹ * (b - l i y / l i x)) (fun i => by
    rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]; conv_lhs => rw [ry i]
    ring) (fun i hi => mul_nonneg d0.le (sub_nonneg.2 (m2 i hi))) ⟨i2, h2, by simp [hb]⟩
  have p2 := step ((b - a)⁻¹ • (y - a • x)) (fun i => (b - a)⁻¹ * (l i y / l i x - a)) (fun i => by
    rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]; conv_lhs => rw [ry i]
    ring) (fun i hi => mul_nonneg d0.le (sub_nonneg.2 (m1 i hi))) ⟨i1, h1, by simp [ha]⟩
  have := add_mem p1 p2
  rwa [← e] at this

/-- **One vector on each ray.** Finitely many vectors generate all cells. Hand proof: (a) of the first comment. -/
theorem ray_gens (ess : ∀ x, (∀ i, l i x = 0) → x = 0) : ∃ (N : Type) (_ : Fintype N) (_ : LinearOrder N) (P : N → E), (∀ n, P n ≠ 0) ∧
    ∀ x, ∃ w : N → ℝ, (∀ n, 0 ≤ w n) ∧ (∀ n, w n ≠ 0 → SameCell l x (P n)) ∧ x = ∑ n, w n • P n := by
  let N : Type := {σ : Λ → SignType // ∃ u, IsRay l u ∧ ∀ i, SignType.sign (l i u) = σ i}
  choose P hP hs using fun n : N => n.2
  refine ⟨N, inferInstance, LinearOrder.lift' (Fintype.equivFin N) (Fintype.equivFin N).injective, P, fun n => (hP n).1, fun x => ?_⟩
  refine AddSubmonoid.closure_induction (motive := fun z _ => ∃ w : N → ℝ, (∀ n, 0 ≤ w n) ∧ (∀ n, w n ≠ 0 → SameCell l x (P n)) ∧ z = ∑ n, w n • P n) ?_ ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (h rfl).elim, by simp⟩ ?_ (ray_sum ess _ x rfl)
  · rintro u ⟨hu, sc⟩
    let n : N := ⟨fun i => SignType.sign (l i u), u, hu, fun _ => rfl⟩
    have sg : ∀ i, SignType.sign (l i (P n)) = SignType.sign (l i u) := hs n
    have z1 : ∀ i, l i (P n) = 0 ↔ l i u = 0 := fun i => by rw [← sign_eq_zero_iff, sg, sign_eq_zero_iff]
    obtain ⟨c, hc⟩ := (hP n).2 u fun i h => (z1 i).1 h
    have c0 : 0 ≤ c := by
      obtain ⟨i, hi⟩ : ∃ i, l i u ≠ 0 := by by_contra q; push Not at q; exact hu.1 (ess u q)
      have e : l i u = c * l i (P n) := (congrArg (l i) hc).trans (by rw [map_smul, smul_eq_mul])
      by_contra q
      push Not at q
      rcases lt_or_gt_of_ne hi with k | k
      · have : l i (P n) < 0 := by rw [← sign_eq_neg_one_iff, sg, sign_eq_neg_one_iff]; exact k
        nlinarith
      · have : 0 < l i (P n) := by rw [← sign_eq_one_iff, sg, sign_eq_one_iff]; exact k
        nlinarith
    have sP : SameCell l x (P n) := fun i => by
      refine ⟨fun h => (z1 i).2 ((sc i).1 h), fun h => ?_, fun h => ?_⟩
      · rcases ((sc i).2.1 h).eq_or_lt with k | k
        · exact ((z1 i).2 k.symm).ge
        · exact (sign_eq_one_iff.1 ((sg i).trans (sign_eq_one_iff.2 k))).le
      · rcases ((sc i).2.2 h).eq_or_lt with k | k
        · exact ((z1 i).2 k).le
        · exact (sign_eq_neg_one_iff.1 ((sg i).trans (sign_eq_neg_one_iff.2 k))).le
    refine ⟨Pi.single n c, fun m => ?_, fun m hm => ?_, ?_⟩
    · by_cases q : m = n
      · rw [q, Pi.single_eq_same]; exact c0
      · rw [Pi.single_eq_of_ne q]
    · by_cases q : m = n
      · rw [q]; exact sP
      · rw [Pi.single_eq_of_ne q] at hm; exact (hm rfl).elim
    · rw [Finset.sum_eq_single n (fun m _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (fun h => absurd (mem_univ _) h), Pi.single_eq_same]; exact hc
  · rintro z z' - - ⟨w, w0, w1, rfl⟩ ⟨w', w0', w1', rfl⟩
    refine ⟨fun n => w n + w' n, fun n => add_nonneg (w0 n) (w0' n), fun n hn => ?_, by simp only [add_smul, Finset.sum_add_distrib]⟩
    by_cases q : w n = 0
    · exact w1' n fun k => hn (by show w n + w' n = 0; rw [q, k, add_zero])
    · exact w1 n q

/-- **The cells, divided into simplicial cones without new rays, by an order of the rays.** Each simplicial cone is in one cell. Hand proof: (b) of the first comment. -/
theorem arrangement_div (ess : ∀ x, (∀ i, l i x = 0) → x = 0) : ∃ (N : Type) (_ : Fintype N) (_ : LinearOrder N) (P : N → E) (𝒯 : Set (Finset N)), CDiv P 𝒯 Set.univ ∧ ∀ σ ∈ 𝒯, ∃ g, ∀ n ∈ σ, SameCell l g (P n) := by
  obtain ⟨N, iF, iL, P, P0, gen⟩ := ray_gens ess
  let C : E → Finset N := fun g => univ.filter fun n => SameCell l g (P n)
  have mC : ∀ {g n}, n ∈ C g ↔ SameCell l g (P n) := by intro g n; simp [C]
  -- the points of a cell
  have inC : ∀ {g x}, x ∈ coneOf P (C g) → SameCell l g x := by
    rintro g x ⟨a, a0, s, rfl⟩ i
    have m : ∀ n, a n ≠ 0 → SameCell l g (P n) := fun n hn => mC.1 (s (mem_supp.2 hn))
    rw [form_sum]
    refine ⟨fun h => Finset.sum_eq_zero fun n _ => ?_, fun h => Finset.sum_nonneg fun n _ => ?_, fun h => Finset.sum_nonpos fun n _ => ?_⟩ <;> by_cases q : a n = 0
    · rw [q, zero_mul]
    · rw [(m n q i).1 h, mul_zero]
    · rw [q, zero_mul]
    · exact mul_nonneg (a0 n) ((m n q i).2.1 h)
    · rw [q, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (a0 n) ((m n q i).2.2 h)
  -- the form that is `|l i|` on the cell of `g`
  let sg : E → Λ → ℝ := fun g i => if 0 ≤ l i g then 1 else -1
  have sg0 : ∀ g i y, SameCell l g y → 0 ≤ sg g i * l i y ∧ (sg g i * l i y = 0 ↔ l i y = 0) := fun g i y h => by
    by_cases q : 0 ≤ l i g
    · simp only [sg, ite_eq_left q, one_mul]; exact ⟨(h i).2.1 q, trivial⟩
    · simp only [sg, ite_eq_right q, neg_one_mul, neg_eq_zero]; exact ⟨neg_nonneg.2 ((h i).2.2 (not_le.1 q).le), trivial⟩
  have mk : ∀ (g : E) (I : Finset Λ), ∃ φ : E →ₗ[ℝ] ℝ, ∀ y, SameCell l g y → 0 ≤ φ y ∧ (φ y = 0 ↔ ∀ i ∈ I, l i y = 0) := fun g I => by
    refine ⟨∑ i ∈ I, sg g i • l i, fun y hy => ?_⟩
    have e : (∑ i ∈ I, sg g i • l i) y = ∑ i ∈ I, sg g i * l i y := by simp [LinearMap.sum_apply]
    rw [e]
    refine ⟨Finset.sum_nonneg fun i _ => (sg0 g i y hy).1, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => (sg0 g i y hy).1]
    exact forall₂_congr fun i _ => (sg0 g i y hy).2
  have F : IsFan P {D | ∃ g, D = C g} := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, rfl⟩
      obtain ⟨φ, hφ⟩ := mk g univ
      refine ⟨empty_subset _, φ, fun n hn => ⟨(hφ _ (mC.1 hn)).1, fun h => ?_, fun h => absurd h (notMem_empty _)⟩⟩
      exact (P0 n (ess _ fun i => ((hφ _ (mC.1 hn)).2.1 h) i (mem_univ _))).elim
    · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
      refine ⟨⟨inter_subset_left, ?_⟩, ?_⟩
      · let bad : Λ → Prop := fun i => ¬ ((l i g' = 0 → l i g = 0) ∧ (0 ≤ l i g' → 0 ≤ l i g) ∧ (l i g' ≤ 0 → l i g ≤ 0))
        obtain ⟨φ, hφ⟩ := mk g (univ.filter bad)
        refine ⟨φ, fun n hn => ⟨(hφ _ (mC.1 hn)).1, ?_⟩⟩
        have hg := mC.1 hn
        rw [(hφ _ hg).2, mem_inter, and_iff_right hn, mC]
        constructor
        · intro h i
          by_cases q : bad i
          · rw [h i (mem_filter.2 ⟨mem_univ _, q⟩)]; simp
          · obtain ⟨q1, q2, q3⟩ := not_not.1 q
            exact ⟨fun k => (hg i).1 (q1 k), fun k => (hg i).2.1 (q2 k), fun k => (hg i).2.2 (q3 k)⟩
        · intro h i hi
          by_contra k
          refine (mem_filter.1 hi).2 ⟨fun q => (k ((h i).1 q)).elim, fun q => ?_, fun q => ?_⟩
          · by_contra r; push Not at r
            exact k (le_antisymm ((hg i).2.2 r.le) ((h i).2.1 q))
          · by_contra r; push Not at r
            exact k (le_antisymm ((h i).2.2 q) ((hg i).2.1 r.le))
      · rintro x ⟨h, h'⟩
        obtain ⟨w, w0, w1, e⟩ := gen x
        exact ⟨w, w0, fun n hn => by have := w1 n (mem_supp.1 hn); exact mem_inter.2 ⟨mC.2 ((inC h).trans this), mC.2 ((inC h').trans this)⟩, e⟩
  obtain ⟨u, f, s, -⟩ := pulling_cones F
  have self : ∀ g, C g ∈ Faces P {D | ∃ g, D = C g} := fun g => ⟨C g, ⟨g, rfl⟩, subset_rfl, 0, fun n hn => by simp [hn]⟩
  refine ⟨N, iF, iL, P, Pulled (Faces P {D | ∃ g, D = C g}), ⟨?_, ?_, fun w w' h h' e => u w w' h.nn h'.nn h.tab h'.tab e, fun x => ⟨fun _ => ?_, fun _ => trivial⟩⟩, ?_⟩
  · exact ⟨_, Pull.nil (self 0)⟩
  · rintro A ⟨G, hG⟩ B hB; exact ⟨G, (s G A hG).2.2 B hB⟩
  · obtain ⟨w, w0, w1, e⟩ := gen x
    obtain ⟨w', w0', p, e'⟩ := (f _ (self x) x).1 ⟨w, w0, fun n hn => mC.2 (w1 n (mem_supp.1 hn)), e⟩
    exact ⟨w', ⟨w0', _, p⟩, e'⟩
  · rintro σ ⟨G, hG⟩
    obtain ⟨_, ⟨g, rfl⟩, k⟩ := hG.mem
    exact ⟨g, fun n hn => mC.1 (k.1 (hG.sub hn))⟩

end arrangement

/-! ### The cube with its square faces cut by an order of the vertices -/

section cube

/-- the names of the vertices of `B = [-1,1]³` -/
def CubeV : Type := Fin 3 → Bool

noncomputable instance : Fintype CubeV := inferInstanceAs (Fintype (Fin 3 → Bool))

/-- the sign of a name -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

/-- the vertex of `B` -/
def cubePt (a : CubeV) : Fin 3 → ℝ := fun i => sgn (a i)

/-- the square face `z i = s` of `B` -/
noncomputable def square (i : Fin 3) (s : Bool) : Finset CubeV := univ.filter fun a => a i = s

theorem sgn_mul (s t : Bool) : sgn s * sgn t = if s = t then 1 else -1 := by cases s <;> cases t <;> simp [sgn]
theorem sgn_abs (s : Bool) : |sgn s| = 1 := by cases s <;> simp [sgn]

/-- the coordinate `i` as a form -/
def crd (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i

variable [LinearOrder CubeV]

theorem square_fan : IsFan cubePt {Q | ∃ i s, Q = square i s} := by
  have key : ∀ i s j t, ∃ φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ a ∈ square i s, 0 ≤ φ (cubePt a) ∧ (φ (cubePt a) = 0 ↔ a ∈ square i s ∩ square j t)) ∧ ∀ a ∈ square j t, φ (cubePt a) ≤ 0 := fun i s j t => by
    refine ⟨sgn s • crd i - sgn t • crd j, fun a ha => ?_, fun a ha => ?_⟩
    · have ha' := (mem_filter.1 ha).2
      have e : (sgn s • crd i - sgn t • crd j) (cubePt a) = 1 - (if t = a j then 1 else -1) := by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        show sgn s * sgn (a i) - sgn t * sgn (a j) = _
        rw [sgn_mul, sgn_mul, ite_eq_left ha'.symm]
      rw [e, mem_inter, and_iff_right ha, square, mem_filter, and_iff_right (mem_univ _)]
      by_cases q : t = a j
      · simp [q]
      · rw [ite_eq_right q]; exact ⟨by norm_num, fun h => by norm_num at h, fun h => (q h.symm).elim⟩
    · have ha' := (mem_filter.1 ha).2
      have e : (sgn s • crd i - sgn t • crd j) (cubePt a) = (if s = a i then 1 else -1) - 1 := by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        show sgn s * sgn (a i) - sgn t * sgn (a j) = _
        rw [sgn_mul, sgn_mul, ite_eq_left ha'.symm]
      rw [e]; split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, s, rfl⟩
    refine ⟨empty_subset _, sgn s • crd i, fun a ha => ?_⟩
    have e : (sgn s • crd i) (cubePt a) = 1 := by
      rw [LinearMap.smul_apply, smul_eq_mul]; show sgn s * sgn (a i) = 1; rw [sgn_mul, ite_eq_left (mem_filter.1 ha).2.symm]
    rw [e]; simp
  · rintro _ ⟨i, s, rfl⟩ _ ⟨j, t, rfl⟩
    obtain ⟨φ, h1, h2⟩ := key i s j t
    refine ⟨⟨inter_subset_left, φ, h1⟩, ?_⟩
    rintro x ⟨⟨a, a0, sa, rfl⟩, b, b0, sb, e⟩
    have p := Finset.sum_nonneg fun v (_ : v ∈ univ) => form_nonneg (fun v hv => (h1 v hv).1) a0 sa v
    have q : ∑ v, b v * φ (cubePt v) ≤ 0 := Finset.sum_nonpos fun v _ => by
      by_cases k : b v = 0
      · rw [k, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (b0 v) (h2 v (sb (mem_supp.2 k)))
    rw [← form_sum] at p q
    rw [← e] at q
    exact ⟨a, a0, in_face h1 a0 sa (le_antisymm q p), rfl⟩

/-- **The boundary of `B` with each square face cut from its first vertex**: the sets of vertices of the triangles, edges and vertices of this division -/
def CubeT : Set (Finset CubeV) := Pulled (Faces cubePt {Q | ∃ i s, Q = square i s})

theorem cubeT_square {A : Finset CubeV} (hA : A ∈ CubeT) : ∃ i s, A ⊆ square i s := by
  obtain ⟨G, hG⟩ := hA
  obtain ⟨_, ⟨i, s, rfl⟩, k⟩ := hG.mem
  exact ⟨i, s, hG.sub.trans k.1⟩

theorem cubeT_li {A : Finset CubeV} (hA : A ∈ CubeT) : LinearIndependent ℝ fun a : A => cubePt a := by
  obtain ⟨G, hG⟩ := hA; exact ((pulling_cones square_fan).2.2.1 G A hG).2.1

theorem cubeT_three {A : Finset CubeV} (hA : A ∈ CubeT) : A.card ≤ 3 := by
  have := (cubeT_li hA).fintype_card_le_finrank
  simpa using this

/-- the cones over the triangles are a division of `ℝ³` -/
theorem cube_div : CDiv cubePt CubeT Set.univ := by
  obtain ⟨u, f, s, -⟩ := pulling_cones square_fan
  have self : ∀ i t, square i t ∈ Faces cubePt {Q | ∃ i s, Q = square i s} := fun i t => ⟨_, ⟨i, t, rfl⟩, subset_rfl, 0, fun n hn => by simp [hn]⟩
  refine ⟨⟨_, Pull.nil (self 0 true)⟩, ?_, fun w w' h h' e => u w w' h.nn h'.nn h.tab h'.tab e, fun z => ⟨fun _ => ?_, fun _ => trivial⟩⟩
  · rintro A ⟨G, hG⟩ B hB; exact ⟨G, (s G A hG).2.2 B hB⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => |z i|) (univ_nonempty (α := Fin 3))
  obtain ⟨t, ht⟩ : ∃ t, z i = |z i| * sgn t := by
    rcases le_total 0 (z i) with k | k
    · exact ⟨true, by simp [sgn, abs_of_nonneg k]⟩
    · exact ⟨false, by simp [sgn, abs_of_nonpos k]⟩
  have inn : z ∈ coneOf cubePt (square i t) := by
    by_contra q
    obtain ⟨φ, h1, h2⟩ := farkas _ _ _ q
    have φe : ∀ y : Fin 3 → ℝ, φ y = ∑ k, y k * φ (Pi.single k 1) := fun y => by
      rw [LinearMap.pi_apply_eq_sum_univ φ y]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
    let a : CubeV := fun k => if k = i then t else decide (φ (Pi.single k 1) < 0)
    have ha : a ∈ square i t := mem_filter.2 ⟨mem_univ _, by simp [a]⟩
    have p := h1 a ha
    rw [φe] at p h2
    have : |z i| * ∑ k, cubePt a k * φ (Pi.single k 1) ≤ ∑ k, z k * φ (Pi.single k 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases ki : k = i
      · subst ki
        have : cubePt a k = sgn t := by show sgn (a k) = _; simp [a]
        rw [this, ← mul_assoc, ← ht]
      · have hk := abs_le.1 (hi k (mem_univ _))
        by_cases n : φ (Pi.single k 1) < 0
        · have : cubePt a k = 1 := by show sgn (a k) = _; simp [a, ki, n, sgn]
          rw [this]; nlinarith [hk.2]
        · have : cubePt a k = -1 := by show sgn (a k) = _; simp [a, ki, n, sgn]
          rw [this]; nlinarith [hk.1]
    nlinarith [mul_nonneg (abs_nonneg (z i)) p]
  obtain ⟨w', w0', p, e'⟩ := (f _ (self i t) z).1 inn
  exact ⟨w', ⟨w0', _, p⟩, e'⟩

/-- the sum of the coefficients is the greatest coordinate -/
theorem cube_level {ζ : CubeV → ℝ} (h : Cw CubeT ζ) : (∀ i s, sgn s * (∑ a, ζ a • cubePt a) i ≤ ∑ a, ζ a) ∧ ∃ i s, sgn s * (∑ a, ζ a • cubePt a) i = ∑ a, ζ a := by
  have e : ∀ i s, sgn s * (∑ a, ζ a • cubePt a) i = ∑ a, ζ a * (if s = a i then 1 else -1) := fun i s => by
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← sgn_mul]; show sgn s * (ζ a * sgn (a i)) = _; ring
  refine ⟨fun i s => ?_, ?_⟩
  · rw [e]; refine Finset.sum_le_sum fun a _ => ?_
    have := h.nn a
    split_ifs <;> linarith
  · obtain ⟨i, s, k⟩ := cubeT_square h.tab
    refine ⟨i, s, ?_⟩
    rw [e]; refine Finset.sum_congr rfl fun a _ => ?_
    by_cases q : ζ a = 0
    · rw [q, zero_mul]
    · rw [ite_eq_left (mem_filter.1 (k (mem_supp.2 q))).2.symm, mul_one]

theorem cube_single (a : CubeV) : {a} ∈ CubeT := by
  obtain ⟨ζ, h, e⟩ := (cube_div.fill (cubePt a)).1 trivial
  obtain ⟨l1, i, s, l2⟩ := cube_level h
  have s1 : ∑ b, ζ b = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← l2, ← e]; show sgn s * sgn (a i) ≤ 1; rw [sgn_mul]; split_ifs <;> norm_num
    · have := l1 0 (a 0); rw [← e] at this; have k : sgn (a 0) * cubePt a 0 = 1 := by show sgn _ * sgn _ = 1; rw [sgn_mul]; simp
      rwa [k] at this
  have on : ∀ b, ζ b ≠ 0 → b = a := fun b hb => by
    refine funext fun k => ?_
    by_contra q
    have u : ∑ c, ζ c * (if a k = c k then (1 : ℝ) else -1) = 1 := by
      have k1 : sgn (a k) * (∑ c, ζ c • cubePt c) k = 1 := by rw [← e]; show sgn _ * sgn _ = 1; rw [sgn_mul]; simp
      refine Eq.trans ?_ k1
      rw [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← sgn_mul]; show _ = sgn (a k) * (ζ c * sgn (c k)); ring
    have lt : ∑ c, ζ c * (if a k = c k then (1 : ℝ) else -1) < ∑ c, ζ c := by
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, mem_univ _, ?_⟩
      · have := h.nn c; split_ifs <;> linarith
      · have : 0 < ζ b := lt_of_le_of_ne (h.nn b) (Ne.symm hb)
        rw [ite_eq_right (fun h => q h.symm)]; linarith
    linarith
  have : supp ζ = {a} := by
    refine Finset.Subset.antisymm (fun b hb => mem_singleton.2 (on b (mem_supp.1 hb))) (singleton_subset_iff.2 (mem_supp.2 fun z => ?_))
    have : ∑ b, ζ b = 0 := Finset.sum_eq_zero fun b _ => by by_contra k; exact k (on b k ▸ z)
    linarith
  exact this ▸ h.tab

end cube

/-! ### The cone over a doubled box, divided by the rule of part (2) -/

section box

variable {V : Type} [Fintype V] [LinearOrder V] {U : Type} [Fintype U] {E : Type} [AddCommGroup E] [Module ℝ E]

/-- the point `τ e + Σ ζ_a B_a` -/
def bp (e : E) (B : V → E) (τ : ℝ) (ζ : V → ℝ) : E := τ • e + ∑ a, ζ a • B a

/-- **The generators inside the cone over a doubled box**: the centre `e`; the vertices `e + r B_a` of the box; the generators `t_u (e + 2r Σ m_{u,a} B_a)` on the boundary of the doubled box, given by the division outside; the mean of the six vertices of the frustum over each triangle `A` -/
noncomputable def inPos (e : E) (B : V → E) (r : ℝ) (t : U → ℝ) (m : U → V → ℝ) : Option V ⊕ U ⊕ Finset V → E
  | .inl none => e
  | .inl (some a) => e + r • B a
  | .inr (.inl u) => t u • (e + (2 * r) • ∑ a, m u a • B a)
  | .inr (.inr A) => e + r • ∑ a, mean 1 A a • B a

/-- **The rule inside the cone over a doubled box**: from the centre over the triangles of the box; and between the box and the doubled box the rule `Table` for a collar (each side from the first vertex of its edge, each frustum from its mean) -/
def InTab (F : Set (Finset V)) (G : Set (Finset U)) (car : U → Finset V) (top : V → U) : Set (Finset (Option V ⊕ U ⊕ Finset V)) :=
  {σ | Table F G car top (univ.filter fun a => Sum.inl (some a) ∈ σ) (univ.filter fun u => Sum.inr (Sum.inl u) ∈ σ) (univ.filter fun A => Sum.inr (Sum.inr A) ∈ σ) ∧
    (Sum.inl none ∉ σ ∨ (∀ u, Sum.inr (Sum.inl u) ∉ σ) ∧ ∀ A, Sum.inr (Sum.inr A) ∉ σ)}

variable {F : Set (Finset V)} {G : Set (Finset U)} {car : U → Finset V} {top : V → U} {m : U → V → ℝ} {e : E} {B' : V → E} {r : ℝ} {t : U → ℝ}

theorem in_tab {w : Option V ⊕ U ⊕ Finset V → ℝ} : supp w ∈ InTab F G car top ↔ Table F G car top (supp fun a => w (.inl (some a))) (supp fun u => w (.inr (.inl u))) (supp fun A => w (.inr (.inr A))) ∧
    (w (.inl none) = 0 ∨ (∀ u, w (.inr (.inl u)) = 0) ∧ ∀ A, w (.inr (.inr A)) = 0) := by
  have h1 : (univ.filter fun a : V => (Sum.inl (some a) : Option V ⊕ U ⊕ Finset V) ∈ supp w) = supp fun a => w (.inl (some a)) := by ext a; simp [mem_supp]
  have h2 : (univ.filter fun u : U => (Sum.inr (Sum.inl u) : Option V ⊕ U ⊕ Finset V) ∈ supp w) = supp fun u => w (.inr (.inl u)) := by ext a; simp [mem_supp]
  have h3 : (univ.filter fun A : Finset V => (Sum.inr (Sum.inr A) : Option V ⊕ U ⊕ Finset V) ∈ supp w) = supp fun A => w (.inr (.inr A)) := by ext a; simp [mem_supp]
  show Table F G car top _ _ _ ∧ _ ↔ _
  rw [h1, h2, h3]
  simp only [mem_supp, not_not]

theorem gen_sum {ι : Type} [Fintype ι] (c : ι → ℝ) (M : ι → V → ℝ) (r : ℝ) : ∑ i, c i • (e + r • ∑ a, M i a • B' a) = (∑ i, c i) • e + ∑ a, (r * ∑ i, c i * M i a) • B' a := by
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 1
  simp only [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by congr 1; ring

/-- the point with the coefficients `w` -/
theorem in_sum (w : Option V ⊕ U ⊕ Finset V → ℝ) : ∑ i, w i • inPos e B' r t m i =
    bp e B' (w (.inl none) + ∑ a, w (.inl (some a)) + ∑ u, w (.inr (.inl u)) * t u + ∑ A, w (.inr (.inr A)))
      fun a => r * pt 1 m (fun a => w (.inl (some a))) (fun u => w (.inr (.inl u)) * t u) (fun A => w (.inr (.inr A))) a := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option]
  have h1 : ∑ a, w (.inl (some a)) • inPos e B' r t m (.inl (some a)) = (∑ a, w (.inl (some a))) • e + ∑ a, (r * w (.inl (some a))) • B' a := by
    simp only [inPos, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]
  have h2 : ∑ u, w (.inr (.inl u)) • inPos e B' r t m (.inr (.inl u)) = (∑ u, w (.inr (.inl u)) * t u) • e + ∑ a, ((2 * r) * ∑ u, w (.inr (.inl u)) * t u * m u a) • B' a := by
    rw [← gen_sum]; exact Finset.sum_congr rfl fun u _ => by rw [inPos, smul_smul]
  have h3 : ∑ A, w (.inr (.inr A)) • inPos e B' r t m (.inr (.inr A)) = (∑ A, w (.inr (.inr A))) • e + ∑ a, (r * ∑ A, w (.inr (.inr A)) * mean 1 A a) • B' a := by
    rw [← gen_sum]; exact Finset.sum_congr rfl fun u _ => by rw [inPos]
  rw [h1, h2, h3]
  show w (.inl none) • e + _ + _ = _
  have h4 : ∀ a, r * pt 1 m (fun a => w (.inl (some a))) (fun u => w (.inr (.inl u)) * t u) (fun A => w (.inr (.inr A))) a = r * w (.inl (some a)) + (2 * r) * ∑ u, w (.inr (.inl u)) * t u * m u a + r * ∑ A, w (.inr (.inr A)) * mean 1 A a := fun a => by
    unfold pt B; ring
  unfold bp
  simp only [h4, add_smul, Finset.sum_add_distrib]
  abel

/-- the coordinates of a point of the collar are on one face -/
theorem pt_face (P : Data F G car top m) (one : ∀ β ∈ G, ∃ A ∈ F, ∀ u ∈ β, car u ⊆ A) {α : V → ℝ} {β : U → ℝ} {γ : Finset V → ℝ} (h : Table F G car top (supp α) (supp β) (supp γ)) : supp (pt 1 m α β γ) ∈ F := by
  obtain ⟨A, hA, z⟩ : ∃ A ∈ F, ∀ a, a ∉ A → pt 1 m α β γ a = 0 := by
    obtain ⟨W, h | ⟨A, hA, -, g, sα, sβ⟩⟩ := h
    · have g0 : ∀ a, ∑ X, γ X * mean 1 X a = 0 := fun a => Finset.sum_eq_zero fun X _ => by rw [supp_empty.1 h X, zero_mul]
      have fin : ∀ A : Finset V, (∀ a, a ∉ A → α a = 0) → (∀ u ∈ supp β, car u ⊆ A) → ∀ a, a ∉ A → pt 1 m α β γ a = 0 := fun A h1 h2 a ha => by
        unfold pt; rw [g0, h1 a ha, B_out P h2 ha]; ring
      have na : ∀ {A : Finset V}, supp α ⊆ A → ∀ a, a ∉ A → α a = 0 := fun {A} s a ha => by by_contra k; exact ha (s (mem_supp.2 k))
      rcases W with ⟨b0, a1⟩ | ⟨a0, b1⟩ | ⟨b1, a, b, -, ab, ⟨s, c⟩ | ⟨s, c⟩⟩
      · exact ⟨_, a1, fin _ (na subset_rfl) fun u hu => by rw [b0] at hu; exact absurd hu (notMem_empty _)⟩
      · obtain ⟨A, hA, k⟩ := one _ b1
        exact ⟨A, hA, fin A (na (by rw [a0]; exact empty_subset _)) k⟩
      · exact ⟨_, ab, fin _ (na (s.trans (by intro x hx; rw [mem_singleton.1 hx]; exact mem_insert_self _ _))) c⟩
      · exact ⟨_, ab, fin _ (na s) fun u hu => by rw [mem_singleton.1 (c hu), (P.tp b).1]; intro x hx; rw [mem_singleton.1 hx]; exact mem_insert_of_mem (mem_singleton_self _)⟩
    · refine ⟨A, hA, fun a ha => ?_⟩
      have a0 : α a = 0 := by by_contra k; exact ha (sα (mem_supp.2 k))
      unfold pt
      rw [a0, B_out P sβ ha, (gam_one g).2, mean, ite_eq_right ha]; ring
  exact P.Fd A hA _ fun a ha => by by_contra k; exact mem_supp.1 ha (z a k)

/-- the level of a point of the collar -/
theorem pt_level (P : Data F G car top m) {α : V → ℝ} {β : U → ℝ} {γ : Finset V → ℝ} (h : Table F G car top (supp α) (supp β) (supp γ)) : ∑ a, pt 1 m α β γ a = ∑ a, α a + 2 * ∑ u, β u + 3 / 2 * ∑ A, γ A := by
  have g : ∑ a, ∑ X, γ X * mean 1 X a = 3 / 2 * ∑ A, γ A := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← Finset.mul_sum]
    by_cases q : γ X = 0
    · rw [q]; ring
    · have c : X.card = 3 := by
        rcases h.2 with k | ⟨A, -, c, k, -⟩
        · exact (q (supp_empty.1 k X)).elim
        · have := mem_supp.2 q; rw [k, mem_singleton] at this; rw [this]; exact c
      rw [mean_sum 1 c]; ring
  unfold pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, g, ← Finset.mul_sum, B_sum P]; ring

theorem pt_smul (c : ℝ) (α : V → ℝ) (β : U → ℝ) (γ : Finset V → ℝ) (a : V) : pt 1 m (fun a => c * α a) (fun u => c * β u) (fun A => c * γ A) a = c * pt 1 m α β γ a := by
  unfold pt B; rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun u _ => by ring
  · exact Finset.sum_congr rfl fun u _ => by ring

/-- the table is uniquely determined for each total weight -/
theorem table_all (P : Data F G car top m) {α α' : V → ℝ} {β β' : U → ℝ} {γ γ' : Finset V → ℝ} (h1 : ∀ a, 0 ≤ α a) (h1' : ∀ a, 0 ≤ α' a) (h2 : ∀ u, 0 ≤ β u) (h2' : ∀ u, 0 ≤ β' u) (h3 : ∀ A, 0 ≤ γ A) (h3' : ∀ A, 0 ≤ γ' A)
    (w : Table F G car top (supp α) (supp β) (supp γ)) (w' : Table F G car top (supp α') (supp β') (supp γ')) (q : ∑ a, α a + ∑ u, β u + ∑ A, γ A = ∑ a, α' a + ∑ u, β' u + ∑ A, γ' A)
    (e : ∀ a, pt 1 m α β γ a = pt 1 m α' β' γ' a) : α = α' ∧ β = β' ∧ γ = γ' := by
  have s1 := Finset.sum_nonneg fun a (_ : a ∈ univ) => h1 a
  have s2 := Finset.sum_nonneg fun a (_ : a ∈ univ) => h2 a
  have s3 := Finset.sum_nonneg fun a (_ : a ∈ univ) => h3 a
  have s1' := Finset.sum_nonneg fun a (_ : a ∈ univ) => h1' a
  have s2' := Finset.sum_nonneg fun a (_ : a ∈ univ) => h2' a
  have s3' := Finset.sum_nonneg fun a (_ : a ∈ univ) => h3' a
  rcases (add_nonneg (add_nonneg s1 s2) s3).eq_or_lt with z | z
  · rw [all_zero h1 (by linarith), all_zero h2 (by linarith), all_zero h3 (by linarith), all_zero h1' (by linarith), all_zero h2' (by linarith), all_zero h3' (by linarith)]
    exact ⟨rfl, rfl, rfl⟩
  · set T := ∑ a, α a + ∑ u, β u + ∑ A, γ A with hT
    have i := inv_pos.2 z
    have := table_inj P one_pos (α := fun a => T⁻¹ * α a) (α' := fun a => T⁻¹ * α' a) (β := fun a => T⁻¹ * β a) (β' := fun a => T⁻¹ * β' a) (γ := fun a => T⁻¹ * γ a) (γ' := fun a => T⁻¹ * γ' a)
      (fun a => mul_nonneg i.le (h1 a)) (fun a => mul_nonneg i.le (h1' a)) (fun a => mul_nonneg i.le (h2 a)) (fun a => mul_nonneg i.le (h2' a)) (fun a => mul_nonneg i.le (h3 a)) (fun a => mul_nonneg i.le (h3' a))
      (by rw [supp_smul i.ne', supp_smul i.ne', supp_smul i.ne']; exact w) (by rw [supp_smul i.ne', supp_smul i.ne', supp_smul i.ne']; exact w')
      (by rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add, ← hT, inv_mul_cancel₀ z.ne'])
      (by rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add, ← q, inv_mul_cancel₀ z.ne'])
      (fun a => by rw [pt_smul, pt_smul, e])
    exact ⟨funext fun a => mul_left_cancel₀ i.ne' (congrFun this.1 a), funext fun a => mul_left_cancel₀ i.ne' (congrFun this.2.1 a), funext fun a => mul_left_cancel₀ i.ne' (congrFun this.2.2 a)⟩

/-- **The rule divides the cone over the doubled box.** `F` is the table of the cut boundary of the box, `Data` the division of the boundary of the doubled box that comes from outside. Hand proof: (d) of the first comment. -/
theorem inside_div (P : Data F G car top m) (one : ∀ β ∈ G, ∃ A ∈ F, ∀ u ∈ β, car u ⊆ A) (r0 : 0 < r) (t0 : ∀ u, 0 < t u)
    (uq : ∀ τ τ' ζ ζ', Cw F ζ → Cw F ζ' → bp e B' τ ζ = bp e B' τ' ζ' → τ = τ' ∧ ζ = ζ') :
    CDiv (inPos e B' r t m) (InTab F G car top) {x | ∃ τ ζ, Cw F ζ ∧ ∑ a, ζ a ≤ 2 * r * τ ∧ x = bp e B' τ ζ} := by
  have st : ∀ w : Option V ⊕ U ⊕ Finset V → ℝ, supp (fun u => w (.inr (.inl u)) * t u) = supp fun u => w (.inr (.inl u)) := fun w => by
    ext u; rw [mem_supp, mem_supp]; exact mul_ne_zero_iff_right (t0 u).ne'
  have emp : Table F G car top ∅ ∅ ∅ := ⟨.inl ⟨rfl, P.F0⟩, .inl rfl⟩
  have down : ∀ A ∈ InTab F G car top, ∀ B ⊆ A, B ∈ InTab F G car top := by
    rintro σ ⟨h, h'⟩ σ' s
    have sV : (univ.filter fun a : V => (Sum.inl (some a) : Option V ⊕ U ⊕ Finset V) ∈ σ') ⊆ univ.filter fun a : V => (Sum.inl (some a) : Option V ⊕ U ⊕ Finset V) ∈ σ := fun a ha => mem_filter.2 ⟨mem_univ _, s (mem_filter.1 ha).2⟩
    have sU : (univ.filter fun a : U => (Sum.inr (Sum.inl a) : Option V ⊕ U ⊕ Finset V) ∈ σ') ⊆ univ.filter fun a : U => (Sum.inr (Sum.inl a) : Option V ⊕ U ⊕ Finset V) ∈ σ := fun a ha => mem_filter.2 ⟨mem_univ _, s (mem_filter.1 ha).2⟩
    have sA : (univ.filter fun a : Finset V => (Sum.inr (Sum.inr a) : Option V ⊕ U ⊕ Finset V) ∈ σ') ⊆ univ.filter fun a : Finset V => (Sum.inr (Sum.inr a) : Option V ⊕ U ⊕ Finset V) ∈ σ := fun a ha => mem_filter.2 ⟨mem_univ _, s (mem_filter.1 ha).2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases h.1 with ⟨b0, a1⟩ | ⟨a0, b1⟩ | ⟨b1, a, b, ab, abF, k⟩
      · exact .inl ⟨subset_empty.1 (b0 ▸ sU), P.Fd _ a1 _ sV⟩
      · exact .inr (.inl ⟨subset_empty.1 (a0 ▸ sV), P.Gd _ b1 _ sU⟩)
      · exact .inr (.inr ⟨P.Gd _ b1 _ sU, a, b, ab, abF, k.imp (fun k => ⟨sV.trans k.1, fun u hu => k.2 u (sU hu)⟩) fun k => ⟨sV.trans k.1, sU.trans k.2⟩⟩)
    · rcases h.2 with k | ⟨A, hA, c, k, k1, k2⟩
      · exact .inl (subset_empty.1 (k ▸ sA))
      · rcases subset_singleton_iff.1 (k ▸ sA) with q | q
        · exact .inl q
        · exact .inr ⟨A, hA, c, q, sV.trans k1, fun u hu => k2 u (sU hu)⟩
    · exact h'.imp (fun k q => k (s q)) fun k => ⟨fun u q => k.1 u (s q), fun A q => k.2 A (s q)⟩
  -- the coordinates
  have co : ∀ w, Cw (InTab F G car top) w → Table F G car top (supp fun a => w (.inl (some a))) (supp fun u => w (.inr (.inl u)) * t u) (supp fun A => w (.inr (.inr A))) ∧
      Cw F (fun a => r * pt 1 m (fun a => w (.inl (some a))) (fun u => w (.inr (.inl u)) * t u) (fun A => w (.inr (.inr A))) a) ∧
      ∑ a, r * pt 1 m (fun a => w (.inl (some a))) (fun u => w (.inr (.inl u)) * t u) (fun A => w (.inr (.inr A))) a = r * (∑ a, w (.inl (some a)) + 2 * ∑ u, w (.inr (.inl u)) * t u + 3 / 2 * ∑ A, w (.inr (.inr A))) := fun w hw => by
    have T := (in_tab.1 hw.tab).1
    rw [← st] at T
    refine ⟨T, ⟨fun a => mul_nonneg r0.le ?_, by rw [supp_smul r0.ne']; exact pt_face P one T⟩, by rw [← Finset.mul_sum, pt_level P T]⟩
    unfold pt mean
    refine add_nonneg (add_nonneg (hw.nn _) (mul_nonneg (by norm_num) (B_nn P (fun u => mul_nonneg (hw.nn _) (t0 u).le) a))) (Finset.sum_nonneg fun A _ => mul_nonneg (hw.nn _) ?_)
    split_ifs <;> norm_num
  have nnU : ∀ w, Cw (InTab F G car top) w → 0 ≤ ∑ u, w (.inr (.inl u)) * t u := fun w hw => Finset.sum_nonneg fun u _ => mul_nonneg (hw.nn _) (t0 u).le
  have nnA : ∀ w, Cw (InTab F G car top) w → 0 ≤ ∑ A, w (.inr (.inr A)) := fun w hw => Finset.sum_nonneg fun u _ => hw.nn _
  have nnV : ∀ w, Cw (InTab F G car top) w → 0 ≤ ∑ a, w (.inl (some a)) := fun w hw => Finset.sum_nonneg fun u _ => hw.nn _
  refine ⟨?_, down, fun w w' hw hw' q => ?_, fun x => ⟨?_, ?_⟩⟩
  · refine ⟨?_, .inl (notMem_empty _)⟩; simpa using emp
  · rw [in_sum, in_sum] at q
    obtain ⟨T, c, L⟩ := co w hw
    obtain ⟨T', c', L'⟩ := co w' hw'
    obtain ⟨τe, ζe⟩ := uq _ _ _ _ c c' q
    have pe : ∀ a, pt 1 m (fun a => w (.inl (some a))) (fun u => w (.inr (.inl u)) * t u) (fun A => w (.inr (.inr A))) a = pt 1 m (fun a => w' (.inl (some a))) (fun u => w' (.inr (.inl u)) * t u) (fun A => w' (.inr (.inr A))) a := fun a => mul_left_cancel₀ r0.ne' (congrFun ζe a)
    have Le := L.symm.trans ((congrArg (fun f : V → ℝ => ∑ a, f a) ζe).trans L')
    have Le := mul_left_cancel₀ r0.ne' Le
    have z0 : ∀ w, Cw (InTab F G car top) w → w (.inl none) = 0 ∨ ∑ u, w (.inr (.inl u)) * t u = 0 ∧ ∑ A, w (.inr (.inr A)) = 0 := fun w hw =>
      (in_tab.1 hw.tab).2.imp id fun k => ⟨Finset.sum_eq_zero fun u _ => by rw [k.1 u, zero_mul], Finset.sum_eq_zero fun A _ => k.2 A⟩
    have n0 : w (.inl none) = w' (.inl none) := by
      have a1 := nnU w hw; have a2 := nnA w hw; have a3 := nnU w' hw'; have a4 := nnA w' hw'
      have a5 := hw.nn (.inl none); have a6 := hw'.nn (.inl none)
      rcases z0 w hw with k | ⟨k1, k2⟩ <;> rcases z0 w' hw' with k' | ⟨k1', k2'⟩
      · rw [k, k']
      · rw [k1', k2'] at Le τe; linarith
      · rw [k1, k2] at Le τe; linarith
      · rw [k1', k2', k1, k2] at Le τe; linarith
    obtain ⟨e1, e2, e3⟩ := table_all P (fun a => hw.nn _) (fun a => hw'.nn _) (fun u => mul_nonneg (hw.nn _) (t0 u).le) (fun u => mul_nonneg (hw'.nn _) (t0 u).le) (fun A => hw.nn _) (fun A => hw'.nn _) T T' (by linarith) pe
    funext i
    rcases i with (_ | a) | u | A
    · exact n0
    · exact congrFun e1 a
    · exact mul_right_cancel₀ (t0 u).ne' (congrFun e2 u)
    · exact congrFun e3 A
  · rintro ⟨τ, ζ, hζ, l, rfl⟩
    have rr : ∀ α : V → ℝ, ∀ a, pt 1 m α (fun _ => 0) (fun _ => 0) a = α a := fun α a => by unfold pt B; simp
    by_cases k : ∑ a, ζ a ≤ r * τ
    · refine ⟨Sum.elim (fun o => o.elim (τ - r⁻¹ * ∑ a, ζ a) fun a => r⁻¹ * ζ a) fun _ => 0, ⟨?_, in_tab.2 ⟨⟨.inl ⟨supp_empty.2 fun _ => rfl, ?_⟩, .inl (supp_empty.2 fun _ => rfl)⟩, .inr ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩, ?_⟩
      · rintro ((_ | a) | i)
        · show 0 ≤ τ - r⁻¹ * ∑ a, ζ a
          rw [sub_nonneg, inv_mul_le_iff₀ r0]; exact k
        · exact mul_nonneg (inv_pos.2 r0).le (hζ.nn a)
        · exact le_rfl
      · show supp (fun a => r⁻¹ * ζ a) ∈ F; rw [supp_smul (inv_pos.2 r0).ne']; exact hζ.tab
      · rw [in_sum]
        simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, zero_mul, Finset.sum_const_zero, add_zero, rr, mul_inv_cancel_left₀ r0.ne', ← Finset.mul_sum, sub_add_cancel]
    · push Not at k
      have z0 : 0 ≤ ∑ a, ζ a := Finset.sum_nonneg fun a _ => hζ.nn a
      have τ0 : 0 < τ := by by_contra q; push Not at q; nlinarith
      have i := inv_pos.2 (mul_pos r0 τ0)
      obtain ⟨α, β, γ, a0, b0, g0, T, s, c⟩ := table_cov P one_pos (z := fun a => (r * τ)⁻¹ * ζ a) (fun a => mul_nonneg i.le (hζ.nn a)) (by rw [supp_smul i.ne']; exact hζ.tab)
        (by rw [← Finset.mul_sum, le_inv_mul_iff₀ (mul_pos r0 τ0)]; linarith) (by rw [← Finset.mul_sum, inv_mul_le_iff₀ (mul_pos r0 τ0)]; linarith)
      have su : supp (fun u => τ * β u * (t u)⁻¹) = supp β := by
        ext u; rw [mem_supp, mem_supp, mul_ne_zero_iff_right (inv_pos.2 (t0 u)).ne', mul_ne_zero_iff_left τ0.ne']
      refine ⟨Sum.elim (fun o => o.elim 0 fun a => τ * α a) (Sum.elim (fun u => τ * β u * (t u)⁻¹) fun A => τ * γ A), ⟨?_, in_tab.2 ⟨?_, .inl rfl⟩⟩, ?_⟩
      · rintro ((_ | a) | u | A)
        · exact le_rfl
        · exact mul_nonneg τ0.le (a0 a)
        · exact mul_nonneg (mul_nonneg τ0.le (b0 u)) (inv_pos.2 (t0 u)).le
        · exact mul_nonneg τ0.le (g0 A)
      · show Table F G car top (supp fun a => τ * α a) (supp fun u => τ * β u * (t u)⁻¹) (supp fun A => τ * γ A)
        rw [su, supp_smul τ0.ne', supp_smul τ0.ne']; exact T
      · rw [in_sum]
        simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, mul_assoc, inv_mul_cancel₀ (t0 _).ne', mul_one, pt_smul, c, zero_add, ← Finset.mul_sum, ← mul_add, s]
        congr 1; funext a; rw [mul_inv, ← mul_assoc, ← mul_assoc]; field_simp
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨T, c, L⟩ := co w hw
    refine ⟨_, _, c, ?_, in_sum w⟩
    rw [L]
    nlinarith [mul_nonneg r0.le (nnA w hw), mul_nonneg r0.le (hw.nn (.inl none)), mul_nonneg r0.le (nnV w hw)]

end box

end MarkedFacets.Remarks.Collar

namespace MarkedFacets.Remarks.Fans

open scoped Classical
open Finset
open MarkedFacets.Remarks.Collar MarkedFacets.Remarks.Boxes
open PL.M6.Secant (cone)

set_option linter.unusedSectionVars false

/-! ### One box in its coordinates -/

section frame

variable [LinearOrder CubeV]

/-- the direction `N b` of the vertex `b` of the box, for `M = (x | N)` -/
noncomputable def dirB (M : M4) (a : CubeV) : E4 := ∑ k, cubePt a k • col M k.succ

theorem boxPt_dir (ρ : ℝ) (M : M4) (a : CubeV) : boxPt ρ M (cubePt a) = col M 0 + ρ • dirB M a := rfl

/-- the first coordinate for the matrix `M` -/
noncomputable def ht (M : M4) : E4 →ₗ[ℝ] ℝ where
  toFun x := lin M⁻¹ x 0
  map_add' x y := by simp
  map_smul' c x := by simp

/-- the other three coordinates -/
noncomputable def sd (M : M4) : E4 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x k := lin M⁻¹ x k.succ
  map_add' x y := by funext k; simp
  map_smul' c x := by funext k; simp

variable {M : M4} (dM : M.det ≠ 0)
include dM

theorem ht_col : ht M (col M 0) = 1 ∧ sd M (col M 0) = 0 := by
  have : col M 0 = lin M (WithLp.toLp 2 (Pi.single 0 1)) := by rw [lin_col, Fin.sum_univ_succ]; simp
  constructor
  · show lin M⁻¹ (col M 0) 0 = 1; rw [this, inv_lin dM]; simp
  · funext k; show lin M⁻¹ (col M 0) k.succ = 0; rw [this, inv_lin dM]; simp

theorem ht_succ (k : Fin 3) : ht M (col M k.succ) = 0 ∧ sd M (col M k.succ) = Pi.single k 1 := by
  have : col M k.succ = lin M (WithLp.toLp 2 (Pi.single k.succ 1)) := by
    rw [lin_col, Finset.sum_eq_single k.succ (fun j _ h => by simp [Pi.single_apply, h]) (by simp)]; simp
  constructor
  · show lin M⁻¹ (col M k.succ) 0 = 0; rw [this, inv_lin dM]; simp [Pi.single_apply, (Fin.succ_ne_zero k).symm]
  · funext j; show lin M⁻¹ (col M k.succ) j.succ = _; rw [this, inv_lin dM]; simp [Pi.single_apply]

theorem dir_co (a : CubeV) : ht M (dirB M a) = 0 ∧ sd M (dirB M a) = cubePt a := by
  unfold dirB
  constructor
  · rw [map_sum]; exact Finset.sum_eq_zero fun k _ => by rw [map_smul, (ht_succ dM k).1, smul_zero]
  · rw [map_sum]; funext j; simp only [map_smul, (ht_succ dM _).2, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]; simp

theorem bp_co (τ : ℝ) (ζ : CubeV → ℝ) : ht M (bp (col M 0) (dirB M) τ ζ) = τ ∧ sd M (bp (col M 0) (dirB M) τ ζ) = ∑ a, ζ a • cubePt a := by
  unfold bp
  constructor
  · rw [map_add, map_smul, (ht_col dM).1, map_sum, Finset.sum_eq_zero fun a _ => by rw [map_smul, (dir_co dM a).1, smul_zero]]; simp
  · rw [map_add, map_smul, (ht_col dM).2, map_sum, smul_zero, zero_add]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, (dir_co dM a).2]

theorem co_ext {x x' : E4} (h : ht M x = ht M x') (h' : sd M x = sd M x') : x = x' := by
  rw [← lin_inv dM x, ← lin_inv dM x']; congr 1
  ext i; exact Fin.cases h (fun k => congrFun h' k) i

theorem bp_uq (τ τ' : ℝ) (ζ ζ' : CubeV → ℝ) (h : Cw CubeT ζ) (h' : Cw CubeT ζ') (e : bp (col M 0) (dirB M) τ ζ = bp (col M 0) (dirB M) τ' ζ') : τ = τ' ∧ ζ = ζ' := by
  refine ⟨by rw [← (bp_co dM τ ζ).1, e, (bp_co dM τ' ζ').1], cube_div.inj ζ ζ' h h' ?_⟩
  rw [← (bp_co dM τ ζ).2, e, (bp_co dM τ' ζ').2]

theorem bp_ex (x : E4) : ∃ ζ, Cw CubeT ζ ∧ x = bp (col M 0) (dirB M) (ht M x) ζ := by
  obtain ⟨ζ, h, e⟩ := (cube_div.fill (sd M x)).1 trivial
  exact ⟨ζ, h, co_ext dM (bp_co dM _ ζ).1.symm (by rw [(bp_co dM _ ζ).2, e])⟩

omit dM in
/-- the form of the facet `(i, s)` of the cone over the box with the factor `ρ` -/
noncomputable def fct (ρ : ℝ) (M : M4) (i : Fin 3) (s : Bool) : E4 →ₗ[ℝ] ℝ := ρ • ht M - sgn s • (LinearMap.proj i ∘ₗ sd M)

omit dM in
theorem fct_apply (ρ : ℝ) (M : M4) (i : Fin 3) (s : Bool) (x : E4) : fct ρ M i s x = ρ * ht M x - sgn s * sd M x i := rfl

theorem fct_nn {ρ τ : ℝ} {ζ : CubeV → ℝ} (h : Cw CubeT ζ) : ((∀ i s, 0 ≤ fct ρ M i s (bp (col M 0) (dirB M) τ ζ)) ↔ ∑ a, ζ a ≤ ρ * τ) ∧ ((∃ i s, fct ρ M i s (bp (col M 0) (dirB M) τ ζ) ≤ 0) ↔ ρ * τ ≤ ∑ a, ζ a) := by
  obtain ⟨l1, i, s, l2⟩ := cube_level h
  simp only [fct_apply, (bp_co dM τ ζ).1, (bp_co dM τ ζ).2]
  exact ⟨⟨fun k => by have := k i s; linarith, fun k i s => by linarith [l1 i s]⟩, ⟨fun ⟨i, s, k⟩ => by linarith [l1 i s], fun k => ⟨i, s, by linarith⟩⟩⟩

theorem cone_fct {ρ : ℝ} (ρ0 : 0 < ρ) (x : E4) : x ∈ BoxCone ρ M ↔ ∀ i s, 0 ≤ fct ρ M i s x := by
  have h0 : x ∈ BoxCone ρ M ↔ ∀ k : Fin 3, |sd M x k| ≤ ρ * ht M x := by rw [cone_pre ρ0 dM]; exact Iff.rfl
  rw [h0]
  simp only [fct_apply]
  refine forall_congr' fun k => ?_
  rw [abs_le, Bool.forall_bool]
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨a, b⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; constructor <;> linarith

theorem cone_bp {ρ : ℝ} (ρ0 : 0 < ρ) (x : E4) : x ∈ BoxCone ρ M ↔ ∃ τ ζ, Cw CubeT ζ ∧ ∑ a, ζ a ≤ ρ * τ ∧ x = bp (col M 0) (dirB M) τ ζ := by
  rw [cone_fct dM ρ0]
  constructor
  · intro h
    obtain ⟨ζ, hζ, e⟩ := bp_ex dM x
    exact ⟨_, ζ, hζ, (fct_nn dM hζ).1.1 (e ▸ h), e⟩
  · rintro ⟨τ, ζ, hζ, l, rfl⟩; exact (fct_nn dM hζ).1.2 l

end frame

/-! ### The hyperplanes through the centre and the faces of the triangles -/

section sectors

variable [LinearOrder CubeV]

/-- the cone over a triangle, an edge or a vertex is given by forms -/
theorem sector : ∃ χ : Finset CubeV → CubeV ⊕ Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ, ∀ A ∈ CubeT, ∀ z, ((∀ a, 0 ≤ χ A (.inl a) z) ∧ ∀ k, χ A (.inr k) z = 0) ↔ ∃ ζ : CubeV → ℝ, (∀ a, 0 ≤ ζ a) ∧ supp ζ ⊆ A ∧ z = ∑ a, ζ a • cubePt a := by
  have one : ∀ A : Finset CubeV, ∃ χ : CubeV ⊕ Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ, A ∈ CubeT → ∀ z, ((∀ a, 0 ≤ χ (.inl a) z) ∧ ∀ k, χ (.inr k) z = 0) ↔ ∃ ζ : CubeV → ℝ, (∀ a, 0 ≤ ζ a) ∧ supp ζ ⊆ A ∧ z = ∑ a, ζ a • cubePt a := fun A => by
    by_cases hA : A ∈ CubeT
    swap
    · exact ⟨0, fun h => (hA h).elim⟩
    have li := cubeT_li hA
    have du : ∀ a : CubeV, ∃ φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ b : A, φ (cubePt b) = if (b : CubeV) = a then 1 else 0) ∧ (a ∉ A → φ = 0) := fun a => by
      by_cases ha : a ∈ A
      · obtain ⟨φ, hφ⟩ := ((Module.Basis.span li).constr ℝ fun b : A => if (b : CubeV) = a then (1 : ℝ) else 0).exists_extend
        refine ⟨φ, fun b => ?_, fun h => (h ha).elim⟩
        have h1 := LinearMap.congr_fun hφ (Module.Basis.span li b)
        rw [LinearMap.comp_apply, Module.Basis.constr_basis] at h1
        rw [← h1]; congr 1
        exact congrArg Subtype.val (Module.Basis.span_apply li b).symm
      · exact ⟨0, fun b => by rw [ite_eq_right fun h : (b : CubeV) = a => ha (h ▸ b.2)]; rfl, fun _ => rfl⟩
    choose φ h1 h2 using du
    have hs : ∀ ζ : CubeV → ℝ, supp ζ ⊆ A → ∀ a, φ a (∑ b, ζ b • cubePt b) = ζ a := fun ζ s a => by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      by_cases ha : a ∈ A
      · rw [Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (mem_univ _) h), h1 a ⟨a, ha⟩]; · simp
        by_cases q : ζ b = 0
        · rw [q, zero_mul]
        · rw [h1 a ⟨b, s (mem_supp.2 q)⟩, ite_eq_right hb, mul_zero]
      · have : ζ a = 0 := by by_contra q; exact ha (s (mem_supp.2 q))
        rw [this, h2 a ha]; simp
    refine ⟨Sum.elim φ fun k => LinearMap.proj k - ∑ a, cubePt a k • φ a, fun _ z => ?_⟩
    have ev : ∀ k, (LinearMap.proj k - ∑ a, cubePt a k • φ a : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) z = z k - (∑ a, φ a z • cubePt a) k := fun k => by
      simp [LinearMap.sum_apply, Finset.sum_apply, mul_comm]
    simp only [Sum.elim_inl, Sum.elim_inr, ev, sub_eq_zero]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨fun a => φ a z, a, fun a ha => by by_contra q; exact mem_supp.1 ha (by rw [h2 a q]; rfl), funext b⟩
    · rintro ⟨ζ, z0, s, rfl⟩
      simp only [hs ζ s]; exact ⟨z0, fun _ => trivial⟩
  choose χ h using one
  exact ⟨χ, fun A hA => h A hA⟩

/-- the names of the hyperplanes of one box -/
abbrev Hyp : Type := (Fin 3 × Bool) ⊕ (Finset CubeV × (CubeV ⊕ Fin 3))

/-- **The hyperplanes of the first step of (2)**: the facets of the cones over the doubled boxes, and hyperplanes that contain the centre of a doubled box and a face of a chosen triangle -/
noncomputable def hyp {J : Type} (χ : Finset CubeV → CubeV ⊕ Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (ρ : ℝ) (M : J → M4) : J × Hyp → E4 →ₗ[ℝ] ℝ := fun h => match h with
  | (j, .inl (i, s)) => fct ρ (M j) i s
  | (j, .inr (A, k)) => χ A k ∘ₗ sd (M j)

end sectors

section cells

variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ N : Type} [Fintype N] {l : Λ → E →ₗ[ℝ] ℝ} {P : N → E}

theorem sum_form (φ : E →ₗ[ℝ] ℝ) (w : N → ℝ) : φ (∑ n, w n • P n) = ∑ n, w n * φ (P n) := by simp

theorem cell_sum {g : E} {w : N → ℝ} (w0 : ∀ n, 0 ≤ w n) (h : ∀ n, w n ≠ 0 → SameCell l g (P n)) : SameCell l g (∑ n, w n • P n) := by
  intro i
  rw [sum_form]
  refine ⟨fun k => Finset.sum_eq_zero fun n _ => ?_, fun k => Finset.sum_nonneg fun n _ => ?_, fun k => Finset.sum_nonpos fun n _ => ?_⟩ <;> by_cases q : w n = 0
  · rw [q, zero_mul]
  · rw [(h n q i).1 k, mul_zero]
  · rw [q, zero_mul]
  · exact mul_nonneg (w0 n) ((h n q i).2.1 k)
  · rw [q, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (w0 n) ((h n q i).2.2 k)

/-- no form of the arrangement changes its sign on a cell, so the sign of a sum is the sign of all its parts -/
theorem parts_le {g : E} {w : N → ℝ} (w0 : ∀ n, 0 ≤ w n) (h : ∀ n, w n ≠ 0 → SameCell l g (P n)) {i : Λ} (s : l i (∑ n, w n • P n) ≤ 0) : ∀ n, w n ≠ 0 → l i (P n) ≤ 0 := fun n hn => by
  rcases le_total (l i g) 0 with k | k
  · exact (h n hn i).2.2 k
  · have nn : ∀ n ∈ univ, 0 ≤ w n * l i (P n) := fun n _ => by
      by_cases q : w n = 0
      · rw [q, zero_mul]
      · exact mul_nonneg (w0 n) ((h n q i).2.1 k)
    rw [sum_form] at s
    have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 (le_antisymm s (Finset.sum_nonneg nn)) n (mem_univ _)
    exact ((mul_eq_zero.1 this).resolve_left hn).le

theorem parts_ge {g : E} {w : N → ℝ} (w0 : ∀ n, 0 ≤ w n) (h : ∀ n, w n ≠ 0 → SameCell l g (P n)) {i : Λ} (s : 0 ≤ l i (∑ n, w n • P n)) : ∀ n, w n ≠ 0 → 0 ≤ l i (P n) := fun n hn => by
  rcases le_total 0 (l i g) with k | k
  · exact (h n hn i).2.1 k
  · have nn : ∀ n ∈ univ, w n * l i (P n) ≤ 0 := fun n _ => by
      by_cases q : w n = 0
      · rw [q, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (w0 n) ((h n q i).2.2 k)
    rw [sum_form] at s
    have := (Finset.sum_eq_zero_iff_of_nonpos nn).1 (le_antisymm (Finset.sum_nonpos nn) s) n (mem_univ _)
    exact ((mul_eq_zero.1 this).resolve_left hn).ge

end cells

/-! ### The trace of the outer division on the boundary of a doubled box -/

section trace

variable [LinearOrder CubeV] {J : Type} [Fintype J] {M : J → M4} {r : ℝ} {χ : Finset CubeV → CubeV ⊕ Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {U : Type} [Fintype U] {p : U → E4} {𝒢 : Set (Finset U)}

/-- the points outside the open cones over the doubled boxes -/
def Outside (r : ℝ) (M : J → M4) : Set E4 := {x | ∀ j, ∃ i s, fct (2 * r) (M j) i s x ≤ 0}

/-- `u` is a generator on the boundary of the cone over the doubled box of `M` -/
def OnBox (r : ℝ) (M : M4) (x : E4) : Prop := ∃ t : ℝ, 0 < t ∧ ∃ ζ : CubeV → ℝ, Cw CubeT ζ ∧ ∑ a, ζ a = 1 ∧ x = t • (col M 0 + (2 * r) • ∑ a, ζ a • dirB M a)

theorem box_bp (M : M4) (t c : ℝ) (ζ : CubeV → ℝ) : t • (col M 0 + c • ∑ a, ζ a • dirB M a) = bp (col M 0) (dirB M) t fun a => t * c * ζ a := by
  unfold bp; rw [smul_add, smul_smul, Finset.smul_sum]; congr 1; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _

variable (r0 : 0 < r) (dM : ∀ j, (M j).det ≠ 0) (hχ : ∀ A ∈ CubeT, ∀ z, ((∀ a, 0 ≤ χ A (.inl a) z) ∧ ∀ k, χ A (.inr k) z = 0) ↔ ∃ ζ : CubeV → ℝ, (∀ a, 0 ≤ ζ a) ∧ supp ζ ⊆ A ∧ z = ∑ a, ζ a • cubePt a)
  (D : CDiv p 𝒢 (Outside r M)) (cell : ∀ σ ∈ 𝒢, ∃ g, ∀ u ∈ σ, SameCell (hyp χ (2 * r) M) g (p u))
include r0 dM hχ D cell

theorem gen_ne {u : U} (hu : {u} ∈ 𝒢) : p u ≠ 0 := fun h => by
  have s : supp (Pi.single u 1 : U → ℝ) = {u} := by ext v; simp [mem_supp, Pi.single_apply]
  have := D.inj (Pi.single u 1) (fun _ => 0) ⟨fun v => by by_cases q : v = u <;> simp [Pi.single_apply, q], s ▸ hu⟩ (cw_zero D.empty) (by simp [Pi.single_apply, ite_smul, h])
  have := congrFun this u; simp at this

/-- a point of the boundary is a sum of generators on the boundary -/
theorem on_box {j : J} {γ : U → ℝ} (hγ : Cw 𝒢 γ) (h1 : ∑ u, γ u • p u ∈ BoxCone (2 * r) (M j)) (h2 : ∑ u, γ u • p u ∈ Outside r M) : ∀ u, γ u ≠ 0 → OnBox r (M j) (p u) := fun u hu => by
  have r2 : 0 < 2 * r := by linarith
  obtain ⟨g, hg⟩ := cell _ hγ.tab
  have hg' : ∀ u, γ u ≠ 0 → SameCell (hyp χ (2 * r) M) g (p u) := fun u hu => hg u (mem_supp.2 hu)
  obtain ⟨i, s, k⟩ := h2 j
  have a1 : fct (2 * r) (M j) i s (p u) ≤ 0 := parts_le (i := (j, Sum.inl (i, s))) hγ.nn hg' k u hu
  have a2 : ∀ i s, 0 ≤ fct (2 * r) (M j) i s (p u) := fun i s => parts_ge (i := (j, Sum.inl (i, s))) hγ.nn hg' ((cone_fct (dM j) r2 _).1 h1 i s) u hu
  obtain ⟨ζ, hζ, e⟩ := bp_ex (dM j) (p u)
  set τ := ht (M j) (p u)
  have b1 := (fct_nn (dM j) hζ).1.1 (e ▸ a2)
  have b2 := (fct_nn (dM j) hζ).2.1 ⟨i, s, e ▸ a1⟩
  have b := le_antisymm b1 b2
  have z0 : 0 ≤ ∑ a, ζ a := Finset.sum_nonneg fun a _ => hζ.nn a
  have τ0 : 0 < τ := by
    rcases (nonneg_of_mul_nonneg_right (b ▸ z0) r2 : 0 ≤ τ).eq_or_lt with q | q
    · refine (gen_ne r0 dM hχ D cell (D.down _ hγ.tab {u} (singleton_subset_iff.2 (mem_supp.2 hu))) ?_).elim
      rw [e, ← q, all_zero hζ.nn (by rw [b, ← q, mul_zero])]; simp [bp]
    · exact q
  have i0 := inv_pos.2 (mul_pos r2 τ0)
  refine ⟨τ, τ0, fun a => (2 * r * τ)⁻¹ * ζ a, cw_mul hζ i0, by rw [← Finset.mul_sum, b, inv_mul_cancel₀ (mul_pos r2 τ0).ne'], ?_⟩
  rw [box_bp]; refine e.trans ?_; congr 1; funext a
  rw [← mul_assoc, mul_comm τ (2 * r), mul_inv_cancel₀ (mul_pos r2 τ0).ne', one_mul]

/-- a simplicial cone on the boundary is over one triangle -/
theorem one_triangle {j : J} {ι : Type} [Fintype ι] {f : ι → U} {c : ι → ℝ} {z : ι → CubeV → ℝ} (c0 : ∀ i, 0 < c i) (hz : ∀ i, Cw CubeT (z i)) (e : ∀ i, p (f i) = c i • (col (M j) 0 + (2 * r) • ∑ a, z i a • dirB (M j) a))
    {β : Finset ι} (hβ : β.image f ∈ 𝒢) : ∃ A ∈ CubeT, ∀ i ∈ β, supp (z i) ⊆ A := by
  have r2 : 0 < 2 * r := by linarith
  obtain ⟨g, hg⟩ := cell _ hβ
  let w : ι → ℝ := fun i => if i ∈ β then 1 else 0
  have w0 : ∀ i, 0 ≤ w i := fun i => by simp only [w]; split_ifs <;> norm_num
  have hg' : ∀ i, w i ≠ 0 → SameCell (hyp χ (2 * r) M) g (p (f i)) := fun i hi => hg _ (mem_image_of_mem _ (by by_contra q; exact hi (by simp [w, q])))
  obtain ⟨ζ, hζ, ez⟩ := bp_ex (dM j) (∑ i, w i • p (f i))
  have sx : sd (M j) (∑ i, w i • p (f i)) = ∑ a, ζ a • cubePt a := by rw [ez, (bp_co (dM j) _ ζ).2]
  obtain ⟨n1, n2⟩ := (hχ _ hζ.tab _).2 ⟨ζ, hζ.nn, subset_rfl, sx⟩
  refine ⟨supp ζ, hζ.tab, fun i hi => ?_⟩
  have hw : w i ≠ 0 := by simp [w, hi]
  have m1 : ∀ a, 0 ≤ χ (supp ζ) (.inl a) (sd (M j) (p (f i))) := fun a => parts_ge (P := fun i => p (f i)) (i := (j, Sum.inr (supp ζ, Sum.inl a))) w0 hg' (n1 a) i hw
  have m2 : ∀ k, χ (supp ζ) (.inr k) (sd (M j) (p (f i))) = 0 := fun k => le_antisymm (parts_le (P := fun i => p (f i)) (i := (j, Sum.inr (supp ζ, Sum.inr k))) w0 hg' (n2 k).le i hw) (parts_ge (P := fun i => p (f i)) (i := (j, Sum.inr (supp ζ, Sum.inr k))) w0 hg' (n2 k).ge i hw)
  obtain ⟨ζ', z0', s', e'⟩ := (hχ _ hζ.tab _).1 ⟨m1, m2⟩
  have c2 : 0 < c i * (2 * r) := mul_pos (c0 i) r2
  have q := cube_div.inj (fun a => c i * (2 * r) * z i a) ζ' (cw_mul (hz i) c2) ⟨z0', cube_div.down _ hζ.tab _ s'⟩ (by
    rw [← e', e, box_bp, (bp_co (dM j) _ _).2])
  rw [← supp_smul (f := z i) c2.ne', q]; exact s'

variable (dis : ∀ i j, i ≠ j → BoxCone (2 * r) (M i) ∩ BoxCone (2 * r) (M j) = {0})
include dis

/-- **The division outside gives a division of the boundary of each doubled box, and this division refines the chosen triangles.** Hand proof: (c) of the first comment. -/
theorem trace_data (j : J) : ∃ (t : {u // OnBox r (M j) (p u)} → ℝ) (m : {u // OnBox r (M j) (p u)} → CubeV → ℝ) (top : CubeV → {u // OnBox r (M j) (p u)}),
    (∀ u, 0 < t u) ∧ (∀ u, Cw CubeT (m u)) ∧ (∀ u : {u // OnBox r (M j) (p u)}, p u = t u • (col (M j) 0 + (2 * r) • ∑ a, m u a • dirB (M j) a)) ∧ Data CubeT {β | β.image Subtype.val ∈ 𝒢} (fun u => supp (m u)) top m ∧
      ∀ β ∈ {β : Finset {u // OnBox r (M j) (p u)} | β.image Subtype.val ∈ 𝒢}, ∃ A ∈ CubeT, ∀ u ∈ β, supp (m u) ⊆ A := by
  have r2 : 0 < 2 * r := by linarith
  choose t t0 m hm m1 e using fun u : {u // OnBox r (M j) (p u)} => u.2
  have one : ∀ β ∈ {β : Finset {u // OnBox r (M j) (p u)} | β.image Subtype.val ∈ 𝒢}, ∃ A ∈ CubeT, ∀ u ∈ β, supp (m u) ⊆ A := fun β hβ => one_triangle r0 dM hχ D cell t0 hm e hβ
  have vi := Subtype.val_injective (p := fun u => OnBox r (M j) (p u))
  -- the point with the weights `β`
  have pnt : ∀ β : {u // OnBox r (M j) (p u)} → ℝ, ∑ u, (β u * (t u)⁻¹) • p u = bp (col (M j) 0) (dirB (M j)) (∑ u, β u) fun a => 2 * r * ∑ u, β u * m u a := fun β => by
    have : ∀ u, (β u * (t u)⁻¹) • p u = β u • (col (M j) 0 + (2 * r) • ∑ a, m u a • dirB (M j) a) := fun u => by rw [e u, smul_smul, mul_assoc, inv_mul_cancel₀ (t0 u).ne', mul_one]
    simp only [this]; exact gen_sum β m (2 * r)
  have st : ∀ β : {u // OnBox r (M j) (p u)} → ℝ, supp (fun u => β u * (t u)⁻¹) = supp β := fun β => by
    ext u; rw [mem_supp, mem_supp]; exact mul_ne_zero_iff_right (inv_pos.2 (t0 u)).ne'
  have cov : ∀ η : CubeV → ℝ, (∀ a, 0 ≤ η a) → ∑ a, η a = 1 → supp η ∈ CubeT → ∃ β : {u // OnBox r (M j) (p u)} → ℝ, (∀ u, 0 ≤ β u) ∧ supp β ∈ {β : Finset {u // OnBox r (M j) (p u)} | β.image Subtype.val ∈ 𝒢} ∧ ∀ a, ∑ u, β u * m u a = η a := fun η η0 η1 ηt => by
    have cη : Cw CubeT fun a => 2 * r * η a := cw_mul ⟨η0, ηt⟩ r2
    have sη : ∑ a, 2 * r * η a = 2 * r * 1 := by rw [← Finset.mul_sum, η1]
    set x := bp (col (M j) 0) (dirB (M j)) 1 fun a => 2 * r * η a with hx
    have x1 : x ∈ BoxCone (2 * r) (M j) := (cone_bp (dM j) r2 x).2 ⟨1, _, cη, sη.le, rfl⟩
    have xn : x ≠ 0 := fun h => by have := (bp_co (dM j) 1 fun a => 2 * r * η a).1; rw [← hx, h, map_zero] at this; norm_num at this
    have x2 : x ∈ Outside r M := fun j' => by
      by_cases q : j' = j
      · subst q; exact (fct_nn (dM j') cη).2.2 sη.ge
      · by_contra k; push Not at k
        have : x ∈ BoxCone (2 * r) (M j') ∩ BoxCone (2 * r) (M j) := ⟨(cone_fct (dM j') r2 x).2 fun i s => (k i s).le, x1⟩
        rw [dis j' j q] at this; exact xn this
    obtain ⟨γ, hγ, eγ⟩ := (D.fill x).1 x2
    have on := on_box r0 dM hχ D cell (j := j) hγ (eγ ▸ x1) (eγ ▸ x2)
    let β : {u // OnBox r (M j) (p u)} → ℝ := fun u => γ u * t u
    have sβ : (supp β).image Subtype.val = supp γ := by
      ext u; rw [mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have k : γ u * t u ≠ 0 := (mem_supp (f := β)).1 hu
        exact mem_supp.2 (left_ne_zero_of_mul k)
      · intro hu; exact ⟨⟨u, on u (mem_supp.1 hu)⟩, mem_supp.2 (mul_ne_zero (mem_supp.1 hu) (t0 _).ne'), rfl⟩
    have β0 : ∀ u, 0 ≤ β u := fun u => mul_nonneg (hγ.nn _) (t0 u).le
    have βG : (supp β).image Subtype.val ∈ 𝒢 := sβ ▸ hγ.tab
    refine ⟨β, β0, βG, ?_⟩
    have xe : x = bp (col (M j) 0) (dirB (M j)) (∑ u, β u) fun a => 2 * r * ∑ u, β u * m u a := by
      rw [← pnt, eγ]; symm
      refine Fintype.sum_of_injective Subtype.val vi _ _ (fun u hu => ?_) fun u => ?_
      · by_contra q
        exact hu ⟨⟨u, on u (left_ne_zero_of_smul q)⟩, rfl⟩
      · simp only [β]; rw [mul_assoc, mul_inv_cancel₀ (t0 u).ne', mul_one]
    obtain ⟨A, hA, sA⟩ := one _ βG
    have c' : Cw CubeT fun a => 2 * r * ∑ u, β u * m u a := cw_mul (w := fun a => ∑ u, β u * m u a) ⟨fun a => Finset.sum_nonneg fun u _ => mul_nonneg (β0 u) ((hm u).nn a), cube_div.down _ hA _ fun a ha => by
      by_contra q
      refine mem_supp.1 ha (Finset.sum_eq_zero fun u _ => ?_)
      by_cases k : β u = 0
      · rw [k, zero_mul]
      · have : m u a = 0 := by by_contra k'; exact q (sA u (mem_supp.2 k) (mem_supp.2 k'))
        rw [this, mul_zero]⟩ r2
    have := (bp_uq (dM j) _ _ _ _ cη c' xe).2
    exact fun a => (mul_left_cancel₀ r2.ne' (congrFun this a)).symm
  -- the copies of the vertices
  have tops : ∀ a, ∃ u : {u // OnBox r (M j) (p u)}, supp (m u) = {a} ∧ ({u} : Finset {u // OnBox r (M j) (p u)}).image Subtype.val ∈ 𝒢 := fun a => by
    obtain ⟨β, β0, βG, h⟩ := cov (Pi.single a 1) (fun b => by by_cases q : b = a <;> simp [Pi.single_apply, q]) (by simp) (by
      have : supp (Pi.single a 1 : CubeV → ℝ) = {a} := by ext b; simp [mem_supp, Pi.single_apply]
      rw [this]; exact cube_single a)
    obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
      by_contra q; push Not at q
      have := h a; simp [q] at this
    have z : ∀ b, b ≠ a → m u b = 0 := fun b hb => by
      have := h b
      rw [Pi.single_eq_of_ne hb] at this
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (β0 u) ((hm u).nn b)).1 this u (mem_univ _))).resolve_left hu
    refine ⟨u, ?_, D.down _ βG _ (image_subset_image (singleton_subset_iff.2 (mem_supp.2 hu)))⟩
    have ma : m u a = 1 := by rw [← m1 u]; exact (Finset.sum_eq_single a (fun b _ hb => z b hb) fun h => absurd (mem_univ _) h).symm
    ext b; rw [mem_supp, mem_singleton]
    exact ⟨fun h => by by_contra q; exact h (z b q), fun h => by rw [h, ma]; exact one_ne_zero⟩
  choose top h1 h2 using tops
  refine ⟨t, m, top, t0, hm, e, ⟨cube_div.empty, cube_div.down, fun A hA => cubeT_three hA, by show Finset.image _ ∅ ∈ 𝒢; rw [image_empty]; exact D.empty, fun A hA B hB => D.down _ hA _ (image_subset_image hB), fun u => (hm u).nn, m1, fun u a => mem_supp.symm, fun a => ⟨h1 a, h2 a⟩, ?_, cov⟩, one⟩
  intro β β' b0 b0' b1 b1' s s' q
  have eq : ∑ u, (β u * (t u)⁻¹) • p u = ∑ u, (β' u * (t u)⁻¹) • p u := by rw [pnt, pnt, b1, b1']; simp only [q]
  have := D.inj (Function.extend Subtype.val (fun u => β u * (t u)⁻¹) 0) (Function.extend Subtype.val (fun u => β' u * (t u)⁻¹) 0)
    ⟨ext_nn vi fun u => mul_nonneg (b0 u) (inv_pos.2 (t0 u)).le, by rw [ext_supp vi, st]; exact s⟩ ⟨ext_nn vi fun u => mul_nonneg (b0' u) (inv_pos.2 (t0 u)).le, by rw [ext_supp vi, st]; exact s'⟩
    (by rw [ext_sum vi, ext_sum vi]; exact eq)
  funext u
  have := congrFun this u
  rw [vi.extend_apply, vi.extend_apply] at this
  exact mul_right_cancel₀ (inv_pos.2 (t0 u)).ne' this

end trace

/-! ### The three parts together -/

section union

variable [LinearOrder CubeV] {J : Type} [Fintype J] {M : J → M4} {r : ℝ} {U : Type} [Fintype U] {p : U → E4} {𝒢 : Set (Finset U)}

/-- the names of the generators: those of the division outside; and for each box the centre, the vertices, the means of the frusta -/
inductive Nam (J U : Type) : Type
  | out : U → Nam J U
  | ctr : J → Nam J U
  | ver : J → CubeV → Nam J U
  | mid : J → Finset CubeV → Nam J U

noncomputable instance : Fintype (Nam J U) :=
  Fintype.ofSurjective (fun s : U ⊕ J ⊕ (J × CubeV) ⊕ (J × Finset CubeV) => match s with
    | .inl u => Nam.out u
    | .inr (.inl j) => Nam.ctr j
    | .inr (.inr (.inl x)) => Nam.ver x.1 x.2
    | .inr (.inr (.inr x)) => Nam.mid x.1 x.2) fun x => by
    rcases x with u | j | ⟨j, a⟩ | ⟨j, A⟩
    · exact ⟨.inl u, rfl⟩
    · exact ⟨.inr (.inl j), rfl⟩
    · exact ⟨.inr (.inr (.inl (j, a))), rfl⟩
    · exact ⟨.inr (.inr (.inr (j, A))), rfl⟩

theorem out_inj : Function.Injective (Nam.out : U → Nam J U) := fun _ _ h => by cases h; rfl

/-- the generators -/
noncomputable def gen (p : U → E4) (r : ℝ) (M : J → M4) : Nam J U → E4
  | .out u => p u
  | .ctr j => col (M j) 0
  | .ver j a => col (M j) 0 + r • dirB (M j) a
  | .mid j A => col (M j) 0 + r • ∑ a, mean 1 A a • dirB (M j) a

/-- the names of one box in the list of all names -/
def nm {U' : Type} (j : J) (f : U' → U) : Option CubeV ⊕ U' ⊕ Finset CubeV → Nam J U
  | .inl none => .ctr j
  | .inl (some a) => .ver j a
  | .inr (.inl u) => .out (f u)
  | .inr (.inr A) => .mid j A

theorem nm_inj {U' : Type} (j : J) {f : U' → U} (hf : Function.Injective f) : Function.Injective (nm j f) := by
  rintro ((_ | a) | u | A) ((_ | b) | u' | A') h <;> simp only [nm, Nam.out.injEq, Nam.ver.injEq, Nam.mid.injEq, true_and, reduceCtorEq] at h
  · rfl
  · rw [h]
  · rw [hf h]
  · rw [h]

/-- the set of the vertices `α` of the box `j`, the generators `τ` of the division outside, and the means `μ` -/
noncomputable def cl (j : J) (α : Finset CubeV) (τ : Finset U) (μ : Finset (Finset CubeV)) : Finset (Nam J U) :=
  α.image (Nam.ver j) ∪ τ.image Nam.out ∪ μ.image (Nam.mid j)

theorem cl_coe (j : J) (α : Finset CubeV) (τ : Finset U) (μ : Finset (Finset CubeV)) : ((cl j α τ μ : Finset (Nam J U)) : Set (Nam J U)) = Nam.ver j '' (α : Set CubeV) ∪ Nam.out '' (τ : Set U) ∪ Nam.mid j '' (μ : Set (Finset CubeV)) := by
  unfold cl; rw [coe_union, coe_union, coe_image, coe_image, coe_image]

theorem cl_image {U' : Type} (j : J) (f : U' → U) (α : Finset CubeV) (β : Finset U') (μ : Finset (Finset CubeV)) :
    cl j α (β.image f) μ = ((α.image fun a => (Sum.inl (some a) : Option CubeV ⊕ U' ⊕ Finset CubeV)) ∪ (β.image fun u => Sum.inr (Sum.inl u)) ∪ μ.image fun A => Sum.inr (Sum.inr A)).image (nm j f) := by
  unfold cl; rw [image_union, image_union, image_image, image_image, image_image, image_image]; rfl

theorem cl_centre {U' : Type} (j : J) (f : U' → U) (α : Finset CubeV) :
    insert (Nam.ctr j) (cl j α ∅ ∅) = (insert (Sum.inl none : Option CubeV ⊕ U' ⊕ Finset CubeV) (α.image fun a => Sum.inl (some a))).image (nm j f) := by
  unfold cl; rw [image_insert, image_image, image_empty, image_empty, union_empty, union_empty]; rfl

theorem in_mk {G : Set (Finset U)} {car : U → Finset CubeV} {top : CubeV → U} {α : Finset CubeV} {β : Finset U} {μ : Finset (Finset CubeV)} (h : Table CubeT G car top α β μ) :
    ((α.image fun a => (Sum.inl (some a) : Option CubeV ⊕ U ⊕ Finset CubeV)) ∪ (β.image fun u => Sum.inr (Sum.inl u)) ∪ μ.image fun A => Sum.inr (Sum.inr A)) ∈ InTab CubeT G car top := by
  refine ⟨?_, .inl (by simp)⟩
  convert h using 1 <;> ext x <;> simp

theorem in_elim {G : Set (Finset U)} {car : U → Finset CubeV} {top : CubeV → U} {σ : Finset (Option CubeV ⊕ U ⊕ Finset CubeV)} (h : σ ∈ InTab CubeT G car top) (G0 : ∅ ∈ G) :
    ∃ β : Finset U, (∀ u, u ∈ β ↔ (Sum.inr (Sum.inl u) : Option CubeV ⊕ U ⊕ Finset CubeV) ∈ σ) ∧ β ∈ G := by
  refine ⟨univ.filter fun u => (Sum.inr (Sum.inl u) : Option CubeV ⊕ U ⊕ Finset CubeV) ∈ σ, fun u => ?_, ?_⟩
  · rw [mem_filter, and_iff_right (mem_univ _)]
  · rcases h.1.1 with k | k | k
    · rw [k.1]; exact G0
    · exact k.2
    · exact k.1

theorem in_mean {G : Set (Finset U)} {car : U → Finset CubeV} {top : CubeV → U} {σ : Finset (Option CubeV ⊕ U ⊕ Finset CubeV)} (h : σ ∈ InTab CubeT G car top) (A : Finset CubeV)
    (hA : (Sum.inr (Sum.inr A) : Option CubeV ⊕ U ⊕ Finset CubeV) ∈ σ) : A ∈ CubeT ∧ A.card = 3 := by
  have m : A ∈ univ.filter fun A : Finset CubeV => (Sum.inr (Sum.inr A) : Option CubeV ⊕ U ⊕ Finset CubeV) ∈ σ := mem_filter.2 ⟨mem_univ _, hA⟩
  rcases h.1.2 with k | ⟨A', hA', c, k, -⟩
  · rw [k] at m; exact absurd m (notMem_empty _)
  · rw [k, mem_singleton] at m; rw [m]; exact ⟨hA', c⟩

theorem in_centre {G : Set (Finset U)} {car : U → Finset CubeV} {top : CubeV → U} {α : Finset CubeV} (h : α ∈ CubeT) :
    insert (Sum.inl none : Option CubeV ⊕ U ⊕ Finset CubeV) (α.image fun a => Sum.inl (some a)) ∈ InTab CubeT G car top := by
  refine ⟨?_, .inr ⟨by simp, by simp⟩⟩
  have : Table CubeT G car top α ∅ ∅ := ⟨.inl ⟨rfl, h⟩, .inl rfl⟩
  convert this using 1 <;> ext x <;> simp

/-- the cone over the face with the vertices `X` of the box with the factor `ρ` -/
noncomputable def Top (ρ : ℝ) (M : M4) (X : Finset CubeV) : Set E4 := cone (fun a => boxPt ρ M (cubePt a)) (X : Set CubeV)

theorem top_sum (ρ : ℝ) (M : M4) (ζ : CubeV → ℝ) : ∑ a, ζ a • boxPt ρ M (cubePt a) = bp (col M 0) (dirB M) (∑ a, ζ a) fun a => ρ * ζ a := by
  simp only [boxPt_dir, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, bp]
  congr 1; exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_comm]

/-- the cone over a box is the union of the cones over the triangles from the centre -/
theorem box_union {ρ : ℝ} (ρ0 : 0 < ρ) {M : M4} (dM : M.det ≠ 0) (x : E4) : x ∈ BoxCone ρ M ↔ ∃ A ∈ CubeT, ∃ c : ℝ, 0 ≤ c ∧ ∃ z ∈ Top ρ M A, x = c • col M 0 + z := by
  rw [cone_bp dM ρ0]
  constructor
  · rintro ⟨τ, ζ, hζ, l, rfl⟩
    refine ⟨supp ζ, hζ.tab, τ - ρ⁻¹ * ∑ a, ζ a, by rw [sub_nonneg, inv_mul_le_iff₀ ρ0]; exact l, _, mem_cone_of (w := fun a => ρ⁻¹ * ζ a) (fun a => mul_nonneg (inv_pos.2 ρ0).le (hζ.nn a)) (fun a ha => mem_coe.2 (mem_supp.2 (right_ne_zero_of_mul ((mem_supp (f := fun a => ρ⁻¹ * ζ a)).1 ha)))), ?_⟩
    rw [top_sum]; unfold bp
    simp only [mul_inv_cancel_left₀ ρ0.ne', ← Finset.mul_sum]
    rw [← add_assoc, ← add_smul, sub_add_cancel]
  · rintro ⟨A, hA, c, c0, z, hz, rfl⟩
    obtain ⟨ζ, z0, s, rfl⟩ := cone_supp hz
    refine ⟨c + ∑ a, ζ a, fun a => ρ * ζ a, cw_mul ⟨z0, cube_div.down _ hA _ fun a ha => mem_coe.1 (s a ha)⟩ ρ0, ?_, ?_⟩
    · rw [← Finset.mul_sum, mul_add]; linarith [mul_nonneg ρ0.le c0]
    · rw [top_sum]; unfold bp; rw [add_smul, add_assoc]

variable {χ : Finset CubeV → CubeV ⊕ Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ} (r0 : 0 < r) (dM : ∀ j, (M j).det ≠ 0) (hχ : ∀ A ∈ CubeT, ∀ z, ((∀ a, 0 ≤ χ A (.inl a) z) ∧ ∀ k, χ A (.inr k) z = 0) ↔ ∃ ζ : CubeV → ℝ, (∀ a, 0 ≤ ζ a) ∧ supp ζ ⊆ A ∧ z = ∑ a, ζ a • cubePt a)
  (D : CDiv p 𝒢 (Outside r M)) (cell : ∀ σ ∈ 𝒢, ∃ g, ∀ u ∈ σ, SameCell (hyp χ (2 * r) M) g (p u))
  (dis : ∀ i j, i ≠ j → BoxCone (2 * r) (M i) ∩ BoxCone (2 * r) (M j) = {0})
include r0 dM

theorem top_on {j : J} {u : U} {X : Finset CubeV} (hX : X ∈ CubeT) (n : p u ≠ 0) (h : p u ∈ Top (2 * r) (M j) X) : OnBox r (M j) (p u) := by
  obtain ⟨ζ, z0, s, e⟩ := cone_supp h
  have r2 : 0 < 2 * r := by linarith
  have p0 : 0 < ∑ a, ζ a := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => z0 a) fun q => n ?_
    rw [e, all_zero z0 q.symm]; simp
  refine ⟨_, p0, fun a => (∑ a, ζ a)⁻¹ * ζ a, cw_mul ⟨z0, cube_div.down _ hX _ fun a ha => mem_coe.1 (s a ha)⟩ (inv_pos.2 p0), by rw [← Finset.mul_sum, inv_mul_cancel₀ p0.ne'], ?_⟩
  rw [e, top_sum, box_bp]; congr 1; funext a; field_simp

theorem top_car {j : J} {x : E4} {X : Finset CubeV} (hX : X ∈ CubeT) {t : ℝ} (t0 : 0 < t) {ζ : CubeV → ℝ} (hζ : Cw CubeT ζ) (e : x = t • (col (M j) 0 + (2 * r) • ∑ a, ζ a • dirB (M j) a)) (h : x ∈ Top (2 * r) (M j) X) : supp ζ ⊆ X := by
  obtain ⟨ξ, z0, s, e'⟩ := cone_supp h
  have r2 : 0 < 2 * r := by linarith
  rw [top_sum] at e'
  rw [box_bp] at e
  have := (bp_uq (dM j) _ _ _ _ (cw_mul hζ (mul_pos t0 r2)) (cw_mul ⟨z0, cube_div.down _ hX _ fun a ha => mem_coe.1 (s a ha)⟩ r2) (e.symm.trans e')).2
  rw [← supp_smul (f := ζ) (mul_pos t0 r2).ne', this, supp_smul r2.ne']
  exact fun a ha => mem_coe.1 (s a ha)

omit r0 dM in
theorem in_top (ρ : ℝ) (M : M4) {A : Finset CubeV} {ζ : CubeV → ℝ} (h : ∀ a, 0 ≤ ζ a) (s : supp ζ ⊆ A) {t : ℝ} (t0 : 0 < t) : t • (col M 0 + ρ • ∑ a, ζ a • dirB M a) ∈ Top ρ M A ∨ ∑ a, ζ a ≠ 1 := by
  by_cases h1 : ∑ a, ζ a = 1
  · left
    have := mem_cone_of (v := fun a => boxPt ρ M (cubePt a)) (w := fun a => t * ζ a) (fun a => mul_nonneg t0.le (h a)) (s := (A : Set CubeV)) fun a ha => mem_coe.2 (s (mem_supp.2 (right_ne_zero_of_mul ((mem_supp (f := fun a => t * ζ a)).1 ha))))
    rw [top_sum] at this
    rw [box_bp]
    rw [← Finset.mul_sum, h1, mul_one] at this
    have e : (fun a => t * ρ * ζ a) = fun a => ρ * (t * ζ a) := funext fun a => by ring
    rw [e]; exact this
  · exact .inr h1

include hχ D cell dis

/-- **The three parts of (2) together divide `ℝ⁴`**, with the printed rule: the cones from the centre over the triangles; the inner triangle of a frustum is not divided; its outer triangle has the division from outside; the side over an edge is divided from the first vertex of the edge; and the frustum is divided from its mean -/
theorem total : ∃ 𝒮 : Set (Finset (Nam J U)), CDiv (gen p r M) 𝒮 Set.univ ∧ (∀ τ : Finset U, τ.image Nam.out ∈ 𝒮 ↔ τ ∈ 𝒢) ∧
    (∀ σ ∈ 𝒮, (∃ τ ∈ 𝒢, σ = τ.image Nam.out) ∨ ∃ j, cone (gen p r M) (σ : Set (Nam J U)) ⊆ BoxCone (2 * r) (M j)) ∧
    (∀ j, ∀ A ∈ CubeT, insert (Nam.ctr j) (cl j A ∅ ∅) ∈ 𝒮) ∧
    (∀ j, ∀ A ∈ CubeT, A.card = 3 → cl j A ∅ {A} ∈ 𝒮 ∧ (∀ τ ∈ 𝒢, (∀ u ∈ τ, p u ∈ Top (2 * r) (M j) A) → cl j ∅ τ {A} ∈ 𝒮) ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≤ b → (∀ τ ∈ 𝒢, (∀ u ∈ τ, p u ∈ Top (2 * r) (M j) {a, b}) → cl j {a} τ {A} ∈ 𝒮) ∧ ∃ u, p u ∈ Top (2 * r) (M j) {b} ∧ cl j {a, b} {u} {A} ∈ 𝒮) ∧
    (∀ j, ∀ τ ∈ 𝒢, (∀ u ∈ τ, p u ∈ BoxCone (2 * r) (M j)) → ∃ A ∈ CubeT, ∀ u ∈ τ, p u ∈ Top (2 * r) (M j) A) ∧
    ∀ σ ∈ 𝒮, ∀ x ∈ σ, gen p r M x ∈ Outside r M → ∃ u, x = Nam.out u := by
  have r2 : 0 < 2 * r := by linarith
  choose t m top t0 mcw e P one using fun j => trace_data r0 dM hχ D cell dis j
  let 𝒯 : Option J → Set (Finset (Nam J U)) := fun o => o.elim (Rename Nam.out 𝒢) fun j => Rename (nm j (Subtype.val : {u // OnBox r (M j) (p u)} → U)) (InTab CubeT {β | β.image Subtype.val ∈ 𝒢} (fun u => supp (m j u)) (top j))
  let X : Option J → Set E4 := fun o => o.elim (Outside r M) fun j => BoxCone (2 * r) (M j)
  have gn : ∀ j i, gen p r M (nm j (Subtype.val : {u // OnBox r (M j) (p u)} → U) i) = inPos (col (M j) 0) (dirB (M j)) r (t j) (m j) i := fun j i => by
    rcases i with (_ | a) | u | A
    · rfl
    · rfl
    · exact e j u
    · rfl
  have Ds : ∀ o, CDiv (gen p r M) (𝒯 o) (X o) := by
    rintro (_ | j)
    · exact CDiv.rename out_inj (fun u => rfl) D
    · have := CDiv.rename (nm_inj j Subtype.val_injective) (gn j) (inside_div (P j) (one j) r0 (t0 j) (bp_uq (dM j)))
      have xe : {x | ∃ τ ζ, Cw CubeT ζ ∧ ∑ a, ζ a ≤ 2 * r * τ ∧ x = bp (col (M j) 0) (dirB (M j)) τ ζ} = BoxCone (2 * r) (M j) := Set.ext fun x => (cone_bp (dM j) r2 x).symm
      rw [xe] at this; exact this
  set 𝒮 : Set (Finset (Nam J U)) := ⋃ o, 𝒯 o with h𝒮
  have up : ∀ {o σ}, σ ∈ 𝒯 o → σ ∈ 𝒮 := fun {o σ} h => Set.mem_iUnion.2 ⟨o, h⟩
  have R : ∀ {j α β μ}, Table CubeT {β | β.image Subtype.val ∈ 𝒢} (fun u => supp (m j u)) (top j) α β μ → cl j α (β.image Subtype.val) μ ∈ 𝒯 (some j) := fun {j α β μ} h =>
    ⟨_, in_mk h, cl_image j _ α β μ⟩
  have ne : ∀ τ ∈ 𝒢, ∀ u ∈ τ, p u ≠ 0 := fun τ hτ u hu => gen_ne r0 dM hχ D cell (D.down _ hτ {u} (singleton_subset_iff.2 hu))
  have back : ∀ {j} {τ : Finset U}, (∀ u ∈ τ, OnBox r (M j) (p u)) → (univ.filter fun u : {u // OnBox r (M j) (p u)} => u.1 ∈ τ).image Subtype.val = τ := fun {j τ} h => by
    ext u; simp only [mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨u, a, b⟩ => b ▸ a, fun hu => ⟨⟨u, h u hu⟩, hu, rfl⟩⟩
  have sel : ∀ {j X}, X ∈ CubeT → ∀ τ ∈ 𝒢, (∀ u ∈ τ, p u ∈ Top (2 * r) (M j) X) → ∃ β : Finset {u // OnBox r (M j) (p u)}, β.image Subtype.val = τ ∧ ∀ u ∈ β, supp (m j u) ⊆ X := fun {j X} hX τ hτ h =>
    ⟨_, back fun u hu => top_on r0 dM hX (ne τ hτ u hu) (h u hu), fun u hu => top_car r0 dM hX (t0 j u) (mcw j u) (e j u) (h u (mem_filter.1 hu).2)⟩
  have key : ∀ j x, x ∈ Outside r M → x ∈ BoxCone (2 * r) (M j) → ∃ w, Cw (𝒯 none) w ∧ Cw (𝒯 (some j)) w ∧ x = ∑ a, w a • gen p r M a := fun j x h1 h2 => by
    obtain ⟨γ, hγ, rfl⟩ := (D.fill x).1 h1
    have on := on_box r0 dM hχ D cell hγ h2 h1
    have s1 : supp (Function.extend (Nam.out : U → Nam J U) γ 0) = (supp γ).image Nam.out := ext_supp out_inj γ
    refine ⟨Function.extend Nam.out γ 0, ⟨ext_nn out_inj hγ.nn, ⟨_, hγ.tab, s1⟩⟩, ⟨ext_nn out_inj hγ.nn, ?_⟩, ?_⟩
    · have b := back fun u hu => on u (mem_supp.1 hu)
      have : Table CubeT {β | β.image Subtype.val ∈ 𝒢} (fun u => supp (m j u)) (top j) ∅ (univ.filter fun u : {u // OnBox r (M j) (p u)} => u.1 ∈ supp γ) ∅ := ⟨.inr (.inl ⟨rfl, by show Finset.image _ _ ∈ 𝒢; rw [b]; exact hγ.tab⟩), .inl rfl⟩
      have := R this
      rw [b] at this; rw [s1]
      simpa [cl] using this
    · rw [ext_sum out_inj]; rfl
  have DU := CDiv.union Ds (by
    rintro (_ | j) (_ | j') n x h1 h2
    · exact (n rfl).elim
    · exact key j' x h1 h2
    · obtain ⟨w, a, b, c⟩ := key j x h2 h1; exact ⟨w, b, a, c⟩
    · have : x ∈ BoxCone (2 * r) (M j) ∩ BoxCone (2 * r) (M j') := ⟨h1, h2⟩
      rw [dis j j' fun q => n (by rw [q])] at this
      exact ⟨fun _ => 0, cw_zero (Ds _).empty, cw_zero (Ds _).empty, by rw [Set.mem_singleton_iff.1 this]; simp⟩)
  have XU : ⋃ o, X o = Set.univ := Set.eq_univ_of_forall fun x => by
    by_cases q : x ∈ Outside r M
    · exact Set.mem_iUnion.2 ⟨none, q⟩
    · have : ∃ j, ∀ i s, 0 < fct (2 * r) (M j) i s x := by
        by_contra k; push Not at k; exact q k
      obtain ⟨j, hj⟩ := this
      exact Set.mem_iUnion.2 ⟨some j, (cone_fct (dM j) r2 x).2 fun i s => (hj i s).le⟩
  rw [XU] at DU
  refine ⟨𝒮, DU, fun τ => ⟨fun h => ?_, fun h => up (o := none) ⟨τ, h, rfl⟩⟩, fun σ h => ?_, fun j A hA => up (o := some j) ⟨_, in_centre hA, cl_centre j _ A⟩, fun j A hA c => ?_, fun j τ hτ h => ?_, fun σ h x hx ox => ?_⟩
  · obtain ⟨o, ho⟩ := Set.mem_iUnion.1 h
    rcases o with _ | j
    · obtain ⟨τ', h', q⟩ := ho
      exact image_injective out_inj q ▸ h'
    · obtain ⟨σ', T0, q⟩ := ho
      obtain ⟨β, hβ, βG⟩ : ∃ β : Finset {u // OnBox r (M j) (p u)}, (∀ u, u ∈ β ↔ (Sum.inr (Sum.inl u) : Option CubeV ⊕ {u // OnBox r (M j) (p u)} ⊕ Finset CubeV) ∈ σ') ∧ β.image Subtype.val ∈ 𝒢 := in_elim T0 (by show Finset.image _ ∅ ∈ 𝒢; rw [image_empty]; exact D.empty)
      convert βG using 1
      ext u
      have : u ∈ τ ↔ (Nam.out u : Nam J U) ∈ σ'.image (nm j (Subtype.val : {u // OnBox r (M j) (p u)} → U)) := by
        rw [← q, mem_image]; exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, hv, k⟩ => out_inj k ▸ hv⟩
      rw [this, mem_image, mem_image]
      constructor
      · rintro ⟨(_ | a) | u' | A, hi, k⟩
        · cases k
        · cases k
        · cases k; exact ⟨u', (hβ _).2 hi, rfl⟩
        · cases k
      · rintro ⟨u', hu, rfl⟩; exact ⟨_, (hβ _).1 hu, rfl⟩
  · obtain ⟨o, ho⟩ := Set.mem_iUnion.1 h
    rcases o with _ | j
    · exact .inl ho
    · refine .inr ⟨j, fun x hx => ?_⟩
      obtain ⟨w, w0, s, rfl⟩ := cone_supp hx
      exact ((Ds (some j)).fill _).2 ⟨w, ⟨w0, (Ds (some j)).down _ ho _ fun i hi => mem_coe.1 (s i hi)⟩, rfl⟩
  · have mean1 : ∀ {α : Finset CubeV} {β : Finset {u // OnBox r (M j) (p u)}}, Wall CubeT {β | β.image Subtype.val ∈ 𝒢} (fun u => supp (m j u)) (top j) α β → α ⊆ A → (∀ u ∈ β, supp (m j u) ⊆ A) → cl j α (β.image Subtype.val) {A} ∈ 𝒮 :=
      fun w h1 h2 => up (R ⟨w, .inr ⟨A, hA, c, rfl, h1, h2⟩⟩)
    refine ⟨by have := mean1 (.inl ⟨rfl, hA⟩) subset_rfl (fun u hu => absurd hu (notMem_empty u)); rwa [image_empty] at this, fun τ hτ h => ?_, fun a ha b hb ab => ?_⟩
    · obtain ⟨β, rfl, hβ⟩ := sel hA τ hτ h
      exact mean1 (.inr (.inl ⟨rfl, hτ⟩)) (empty_subset _) hβ
    have abA : ({a, b} : Finset CubeV) ⊆ A := insert_subset ha (singleton_subset_iff.2 hb)
    have abF := cube_div.down _ hA _ abA
    refine ⟨fun τ hτ h => ?_, (top j b).1, ?_, ?_⟩
    · obtain ⟨β, rfl, hβ⟩ := sel abF τ hτ h
      exact mean1 (.inr (.inr ⟨hτ, a, b, ab, abF, .inl ⟨subset_rfl, hβ⟩⟩)) (singleton_subset_iff.2 ha) fun u hu => (hβ u hu).trans abA
    · rw [e j]; exact (in_top (2 * r) (M j) ((P j).m0 _) ((P j).tp b).1.subset (t0 j _)).resolve_right (not_not.2 ((P j).m1 _))
    · have := mean1 (.inr (.inr ⟨((P j).tp b).2, a, b, ab, abF, .inr ⟨subset_rfl, subset_rfl⟩⟩)) abA fun u hu => by rw [mem_singleton.1 hu, ((P j).tp b).1]; exact singleton_subset_iff.2 hb
      rwa [image_singleton] at this
  · have on : ∀ u ∈ τ, OnBox r (M j) (p u) := fun u hu => by
      have s : supp (Pi.single u 1 : U → ℝ) = {u} := by ext v; simp [mem_supp, Pi.single_apply]
      have c : Cw 𝒢 (Pi.single u 1 : U → ℝ) := ⟨fun v => by by_cases q : v = u <;> simp [Pi.single_apply, q], s ▸ D.down _ hτ _ (singleton_subset_iff.2 hu)⟩
      have x : ∑ v, (Pi.single u 1 : U → ℝ) v • p v = p u := by simp [Pi.single_apply, ite_smul]
      exact on_box r0 dM hχ D cell c (by rw [x]; exact h u hu) ((D.fill _).2 ⟨_, c, rfl⟩) u (by simp)
    have b := back on
    obtain ⟨A, hA, k⟩ := one j _ (show Finset.image _ _ ∈ 𝒢 from b.symm ▸ hτ)
    refine ⟨A, hA, fun u hu => ?_⟩
    have := (in_top (2 * r) (M j) ((P j).m0 ⟨u, on u hu⟩) (k ⟨u, on u hu⟩ (mem_filter.2 ⟨mem_univ _, hu⟩)) (t0 j ⟨u, on u hu⟩)).resolve_right (not_not.2 ((P j).m1 _))
    rw [← e j] at this; exact this
  · obtain ⟨o, ho⟩ := Set.mem_iUnion.1 h
    rcases o with _ | j
    · obtain ⟨τ, -, rfl⟩ := ho
      obtain ⟨u, -, q⟩ := mem_image.1 hx; exact ⟨u, q.symm⟩
    · obtain ⟨σ', T0, rfl⟩ := ho
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have no : ∀ ζ : CubeV → ℝ, (∀ a, 0 ≤ ζ a) → supp ζ ∈ CubeT → ∑ a, ζ a ≤ 3 / 2 → col (M j) 0 + r • ∑ a, ζ a • dirB (M j) a ∉ Outside r M := fun ζ z0 zt zs k => by
        have q := box_bp (M j) 1 r ζ
        rw [one_smul] at q
        have := (fct_nn (dM j) (cw_mul (w := ζ) ⟨z0, zt⟩ r0) (ρ := 2 * r) (τ := 1)).2.1 (by simpa only [one_mul, q] using k j)
        rw [← Finset.mul_sum] at this
        nlinarith
      rcases i with (_ | a) | u | A
      · refine (no (fun _ => 0) (fun _ => le_rfl) (by rw [supp_zero]; exact cube_div.empty) (by norm_num) ?_).elim
        have : col (M j) 0 ∈ Outside r M := ox
        simpa using this
      · refine (no (Pi.single a 1) (fun b => by by_cases q : b = a <;> simp [Pi.single_apply, q]) ?_ (by simp; norm_num) ?_).elim
        · have : supp (Pi.single a 1 : CubeV → ℝ) = {a} := by ext b; simp [mem_supp, Pi.single_apply]
          rw [this]; exact cube_single a
        · have : col (M j) 0 + r • dirB (M j) a ∈ Outside r M := ox
          simpa [Pi.single_apply, ite_smul] using this
      · exact ⟨_, rfl⟩
      · obtain ⟨hA', c⟩ := in_mean T0 A hi
        refine (no (mean 1 A) (fun a => by unfold mean; split_ifs <;> norm_num) (cube_div.down _ hA' _ fun a ha => by by_contra k; exact mem_supp.1 ha (by unfold mean; rw [ite_eq_right k])) (by rw [mean_sum 1 c]; norm_num) ox).elim

end union

/-! ### The constant fan -/

section constant

variable [LinearOrder CubeV] {J : Type} [Fintype J]

/-- the names of the triangles of the cut boundary of `B` -/
abbrev Tri : Type := {A : Finset CubeV // A ∈ CubeT ∧ A.card = 3}

/-- **The constant complete simplicial fan of (2)**, with the generators `v` and the table `K`: `ctr j` is the name of the centre of the box `j`, `ver j a` the name of its vertex `a`, `mid j A` the name of the mean of the frustum over the triangle `A` -/
structure FirstFan (r : ℝ) (M : J → M4) {W : Type} [Fintype W] (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W) : Prop where
  /-- it is a complete fan -/
  fan : PL.M6.Secant.IsFan v K
  /-- each name is the name of a ray -/
  used : ∀ w, {w} ∈ K
  /-- it is simplicial -/
  indep : ∀ s ∈ K, LinearIndependent ℝ fun w : s => v w
  v_ctr : ∀ j, v (ctr j) = col (M j) 0
  v_ver : ∀ j a, v (ver j a) = boxPt r (M j) (cubePt a)
  /-- the mean of the six vertices of the frustum -/
  v_mid : ∀ j A, v (mid j A) = (1 / 6 : ℝ) • ∑ a ∈ A.1, (boxPt r (M j) (cubePt a) + boxPt (2 * r) (M j) (cubePt a))
  /-- each cone is outside the open cones over the doubled boxes, or in the cone over one doubled box -/
  parts : ∀ s ∈ K, (∀ w ∈ s, v w ∈ Outside r M) ∨ ∃ j, cone v s ⊆ BoxCone (2 * r) (M j)
  /-- the division of the boundary of the doubled box refines the chosen triangles -/
  refines : ∀ j, ∀ s ∈ K, (∀ w ∈ s, v w ∈ Outside r M ∧ v w ∈ BoxCone (2 * r) (M j)) → ∃ A ∈ CubeT, ∀ w ∈ s, v w ∈ Top (2 * r) (M j) A
  /-- inside the cone over the box: the cones over the triangles from the centre -/
  inside : ∀ j, ∀ A ∈ CubeT, insert (ctr j) (ver j '' (A : Set CubeV)) ∈ K
  /-- the inner triangle of the frustum is not divided; the frustum is divided from the mean -/
  inner : ∀ j (A : Tri), insert (mid j A) (ver j '' (A.1 : Set CubeV)) ∈ K
  /-- the outer triangle of the frustum has the division from outside -/
  outer : ∀ j (A : Tri), ∀ s ∈ K, (∀ w ∈ s, v w ∈ Top (2 * r) (M j) A.1) → insert (mid j A) s ∈ K
  /-- the side over the edge `a ≤ b` is divided from its first vertex `a`: over the given division of the outer edge -/
  side : ∀ j (A : Tri), ∀ a ∈ A.1, ∀ b ∈ A.1, a ≤ b → ∀ s ∈ K, (∀ w ∈ s, v w ∈ Top (2 * r) (M j) {a, b}) → insert (mid j A) (insert (ver j a) s) ∈ K
  /-- the side over the edge `a ≤ b` is divided from its first vertex `a`: over the edge from `b` to the outer copy of `b` -/
  last : ∀ j (A : Tri), ∀ a ∈ A.1, ∀ b ∈ A.1, a ≤ b → ∃ u, v u ∈ Top (2 * r) (M j) {b} ∧ {mid j A, ver j a, ver j b, u} ∈ K

theorem bounds {ι : Type} [Fintype ι] (f : ι → E4) : ∃ a : ℝ, 1 ≤ a ∧ ∀ i, f i ≠ 0 → 1 / a ≤ ‖f i‖ ∧ ‖f i‖ ≤ a := by
  have s1 := Finset.sum_nonneg fun i (_ : i ∈ univ) => norm_nonneg (f i)
  have s2 := Finset.sum_nonneg fun i (_ : i ∈ univ) => inv_nonneg.2 (norm_nonneg (f i))
  refine ⟨1 + ∑ i, ‖f i‖ + ∑ i, ‖f i‖⁻¹, by linarith, fun i hi => ?_⟩
  have h1 := Finset.single_le_sum (f := fun i => ‖f i‖) (fun i _ => norm_nonneg _) (mem_univ i)
  have h2 := Finset.single_le_sum (f := fun i => ‖f i‖⁻¹) (fun i _ => inv_nonneg.2 (norm_nonneg _)) (mem_univ i)
  refine ⟨?_, by linarith⟩
  rw [one_div]; exact inv_le_of_inv_le₀ (norm_pos_iff.2 hi) (by linarith)

theorem small_sub {A : Type} [Fintype A] {q : A → Prop} {v : A → E4} {k : ℕ} {a ϑ μ : ℝ} {s : Set {i // q i}} (H : PL.M6.Secant.Small k a ϑ μ v (Subtype.val '' s)) : PL.M6.Secant.Small k a ϑ μ (fun i : {i // q i} => v i) s := by
  obtain ⟨f, f1, f2, f3⟩ := H
  have fm : ∀ i, f i ∈ Subtype.val '' s := fun i => f2 ▸ Set.mem_range_self i
  choose g g1 g2 using fm
  refine ⟨g, fun i j h => f1 (by rw [← g2, ← g2, h]), Set.ext fun x => ⟨?_, fun hx => ?_⟩, ?_⟩
  · rintro ⟨i, rfl⟩; exact g1 i
  · obtain ⟨i, hi⟩ : x.1 ∈ Set.range f := f2 ▸ Set.mem_image_of_mem _ hx
    exact ⟨i, Subtype.ext ((g2 i).trans hi)⟩
  · simp only [g2]; exact f3

theorem top_outside {r : ℝ} {M : J → M4} (r0 : 0 < r) (dM : ∀ j, (M j).det ≠ 0) (dis : ∀ i j, i ≠ j → BoxCone (2 * r) (M i) ∩ BoxCone (2 * r) (M j) = {0}) {j : J} {X : Finset CubeV} (hX : X ∈ CubeT) {x : E4} (h : x ∈ Top (2 * r) (M j) X) :
    x ∈ Outside r M := fun j' => by
  have r2 : 0 < 2 * r := by linarith
  obtain ⟨ζ, z0, s, e⟩ := cone_supp h
  rw [top_sum] at e
  have c : Cw CubeT fun a => 2 * r * ζ a := cw_mul ⟨z0, cube_div.down _ hX _ fun a ha => mem_coe.1 (s a ha)⟩ r2
  by_cases q : j' = j
  · subst q; rw [e]; exact (fct_nn (dM j') c).2.2 (Finset.mul_sum _ _ _).le
  · by_contra k; push Not at k
    have : x ∈ BoxCone (2 * r) (M j') ∩ BoxCone (2 * r) (M j) := ⟨(cone_fct (dM j') r2 x).2 fun i s => (k i s).le, (cone_bp (dM j) r2 x).2 ⟨_, _, c, (Finset.mul_sum _ _ _).ge, e⟩⟩
    rw [dis j' j q] at this
    have := k 0 true; rw [Set.mem_singleton_iff.1 ‹x ∈ ({0} : Set E4)›, map_zero] at this; exact lt_irrefl _ this

theorem mid_mean (r : ℝ) (M : M4) {A : Finset CubeV} (c : A.card = 3) : col M 0 + r • ∑ a, mean 1 A a • dirB M a = (1 / 6 : ℝ) • ∑ a ∈ A, (boxPt r M (cubePt a) + boxPt (2 * r) M (cubePt a)) := by
  have h1 : ∑ a, mean 1 A a • dirB M a = (1 / 2 : ℝ) • ∑ a ∈ A, dirB M a := by
    unfold mean; simp only [ite_smul, zero_smul, Finset.sum_ite_mem, univ_inter, Finset.smul_sum]; norm_num
  have h2 : ∀ a, boxPt r M (cubePt a) + boxPt (2 * r) M (cubePt a) = (2 : ℝ) • col M 0 + (3 * r) • dirB M a := fun a => by
    rw [boxPt_dir, boxPt_dir, two_smul, show 3 * r = r + 2 * r by ring, add_smul]; abel
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_const, c, ← Finset.smul_sum]
  rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · norm_num
  · congr 1; ring

theorem hyp_ess [Nonempty J] {r : ℝ} (r0 : 0 < r) {M : J → M4} (dM : ∀ j, (M j).det ≠ 0) (χ : Finset CubeV → CubeV ⊕ Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (x : E4) (h : ∀ i, hyp χ (2 * r) M i x = 0) : x = 0 := by
  let j := Classical.arbitrary J
  have h1 : ∀ i, 2 * r * ht (M j) x - 1 * sd (M j) x i = 0 := fun i => h (j, .inl (i, true))
  have h2 : ∀ i, 2 * r * ht (M j) x - (-1) * sd (M j) x i = 0 := fun i => h (j, .inl (i, false))
  refine co_ext (dM j) ?_ (funext fun i => ?_)
  · rw [map_zero]; have a := h1 0; have b := h2 0
    have : r * ht (M j) x = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left r0.ne'
  · rw [map_zero, Pi.zero_apply]; linarith [h1 i, h2 i]

/-- a division of the space into simplicial cones is a complete simplicial fan -/
theorem simplicial_fan {A : Type} [Fintype A] {v : A → E4} {𝒮 : Set (Finset A)} (D : CDiv v 𝒮 Set.univ) : PL.M6.Secant.IsFan v {s | ∃ σ ∈ 𝒮, s = (σ : Set A)} := by
  have F := fan_of (v := v) (J := Empty) (𝒮 := 𝒮) (R := fun _ => ∅) D.empty D.down D.inj (fun x => .inr ((D.fill x).1 trivial)) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) fun j => j.elim
  have e : ({s | ∃ _ : Empty, s = ((∅ : Finset A) : Set A)} ∪ {s | ∃ σ ∈ 𝒮, s = (σ : Set A)} : Set (Set A)) = {s | ∃ σ ∈ 𝒮, s = (σ : Set A)} := by
    ext s; exact ⟨fun h => h.resolve_left fun ⟨j, _⟩ => j.elim, .inr⟩
  rw [e] at F; exact F

theorem sub_fan {A : Type} [Fintype A] {v : A → E4} {K : Set (Set A)} (H : PL.M6.Secant.IsFan v K) (iW : Fintype {i // {i} ∈ K}) : PL.M6.Secant.IsFan (fun i : {i // {i} ∈ K} => v i) {s | Subtype.val '' s ∈ K} := by
  have := fan_sub H
  convert this

theorem cone_im {A W : Type} [Fintype A] [Fintype W] {f : W → A} (hf : Function.Injective f) {u : A → E4} {s : Set W} {x : E4} (h : x ∈ cone (fun w => u (f w)) s) : x ∈ cone u (f '' s) := by
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp h
  rw [← ext_sum hf]
  refine mem_cone_of (ext_nn hf w0) fun i hi => ?_
  rw [ext_supp hf, mem_image] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  exact Set.mem_image_of_mem _ (w1 k hk)

/-- a cone of the fan that is outside has only names from outside -/
theorem out_names {U : Type} [Fintype U] {𝒮 : Set (Finset (Nam J U))} {𝒢 : Set (Finset U)} {q : Nam J U → Prop} (p1 : ∀ τ : Finset U, τ.image Nam.out ∈ 𝒮 ↔ τ ∈ 𝒢) (p6 : ∀ σ ∈ 𝒮, ∀ x ∈ σ, q x → ∃ u, x = Nam.out u)
    {σ : Finset (Nam J U)} (hσ : σ ∈ 𝒮) (h : ∀ x ∈ σ, q x) : ∃ τ ∈ 𝒢, σ = τ.image Nam.out := by
  have e : (univ.filter fun u : U => Nam.out u ∈ σ).image Nam.out = σ := by
    ext x; rw [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (mem_filter.1 hu).2
    · intro hx
      obtain ⟨u, rfl⟩ := p6 σ hσ x hx (h x hx)
      exact ⟨u, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
  exact ⟨_, (p1 _).1 (by rw [e]; exact hσ), e.symm⟩

/-- The division of `total` gives the fan: one step of the next theorem. Hand proof: (d), (e) of the first comment. -/
theorem total_fan {r : ℝ} (r0 : 0 < r) {M : J → M4} (dM : ∀ j, (M j).det ≠ 0) (dis : ∀ i j, i ≠ j → BoxCone (2 * r) (M i) ∩ BoxCone (2 * r) (M j) = {0}) {U : Type} [Fintype U] {p : U → E4} {𝒢 : Set (Finset U)}
    {χ : Finset CubeV → CubeV ⊕ Fin 3 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ} (hχ : ∀ A ∈ CubeT, ∀ z, ((∀ a, 0 ≤ χ A (.inl a) z) ∧ ∀ k, χ A (.inr k) z = 0) ↔ ∃ ζ : CubeV → ℝ, (∀ a, 0 ≤ ζ a) ∧ supp ζ ⊆ A ∧ z = ∑ a, ζ a • cubePt a)
    (D : CDiv p 𝒢 (Outside r M)) (cell : ∀ σ ∈ 𝒢, ∃ g, ∀ u ∈ σ, SameCell (hyp χ (2 * r) M) g (p u)) :
    ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W),
      FirstFan r M K v ctr ver mid ∧ (∀ w, v w ≠ 0 ∧ ((∃ u, {u} ∈ 𝒢 ∧ v w = p u) ∨ ∃ x : Nam J Empty, v w = gen (fun _ => 0) r M x)) ∧
        ∀ s ∈ K, (∃ j, cone v s ⊆ BoxCone (2 * r) (M j)) ∨ ∃ τ ∈ 𝒢, v '' s = p '' (τ : Set U) ∧ ∀ (k : ℕ) (a ϑ μ : ℝ), PL.M6.Secant.Small k a ϑ μ p (τ : Set U) → PL.M6.Secant.Small k a ϑ μ v s := by
  obtain ⟨𝒮, DU, p1, p2, p3, p4, p5, p6⟩ := total r0 dM hχ D cell dis
  have F0 := simplicial_fan DU
  set K0 : Set (Set (Nam J U)) := {s | ∃ σ ∈ 𝒮, s = (σ : Set (Nam J U))} with hK0
  have mK : ∀ s, s ∈ K0 ↔ ∃ σ ∈ 𝒮, s = (σ : Set (Nam J U)) := fun s => Iff.rfl
  have sK : ∀ σ ∈ 𝒮, ∀ x ∈ σ, {x} ∈ K0 := fun σ h x hx => (mK _).2 ⟨{x}, DU.down _ h _ (singleton_subset_iff.2 hx), by simp⟩
  let W : Type := {i // {i} ∈ K0}
  letI iW : Fintype W := Fintype.ofInjective (Subtype.val : W → Nam J U) Subtype.val_injective
  have F1 := sub_fan F0 iW
  let v : W → E4 := fun i => gen p r M i
  let K : Set (Set W) := {s | Subtype.val '' s ∈ K0}
  let ctr : J → W := fun j => ⟨.ctr j, sK _ (p3 j ∅ cube_div.empty) _ (mem_insert_self _ _)⟩
  let ver : J → CubeV → W := fun j a => ⟨.ver j a, sK _ (p3 j {a} (cube_single a)) _ (by simp [cl])⟩
  let mid : J → Tri → W := fun j A => ⟨.mid j A.1, sK _ (p4 j A.1 A.2.1 A.2.2).1 _ (by simp [cl])⟩
  -- the names of a cone outside
  have outs : ∀ s ∈ K, (∀ w ∈ s, v w ∈ Outside r M) → ∃ τ ∈ 𝒢, Subtype.val '' s = ((τ.image Nam.out : Finset (Nam J U)) : Set (Nam J U)) ∧ ∀ u ∈ τ, ∃ w ∈ s, v w = p u := fun s hs h => by
    obtain ⟨σ, hσ, e⟩ := (mK _).1 hs
    have hx : ∀ x ∈ σ, ∃ w ∈ s, w.1 = x := fun x hx => (Set.ext_iff.1 e x).2 (mem_coe.2 hx)
    obtain ⟨τ, hτ, q⟩ := out_names p1 p6 hσ fun x h1 => by
      obtain ⟨w, hw, k⟩ := hx x h1
      rw [← k]; exact h w hw
    refine ⟨τ, hτ, by rw [e, q], fun u hu => ?_⟩
    obtain ⟨w, hw, k⟩ := hx (Nam.out u) (by rw [q]; exact mem_image_of_mem _ hu)
    exact ⟨w, hw, congrArg (gen p r M) k⟩
  have csub : ∀ (s : Set W) (x : E4), x ∈ cone v s → x ∈ cone (gen p r M) (Subtype.val '' s) := fun s x hx => cone_im (f := (Subtype.val : W → Nam J U)) Subtype.val_injective hx
  have tO : ∀ {j X x}, X ∈ CubeT → x ∈ Top (2 * r) (M j) X → x ∈ Outside r M := fun hX h => top_outside r0 dM dis hX h
  refine ⟨W, iW, K, v, ctr, ver, mid, ⟨F1, ?_, ?_, fun j => rfl, fun j a => rfl, fun j A => mid_mean r (M j) A.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro w; show Subtype.val '' {w} ∈ K0; rw [Set.image_singleton]; exact w.2
  · intro s hs
    obtain ⟨σ, hσ, e⟩ := (mK _).1 hs
    have := cw_li DU.down DU.inj hσ
    exact this.comp (fun w : s => (⟨w.1.1, mem_coe.1 (e ▸ Set.mem_image_of_mem _ w.2)⟩ : σ)) fun w w' q => Subtype.ext (Subtype.ext (congrArg (fun z : σ => z.1) q))
  · intro s hs
    obtain ⟨σ, hσ, e⟩ := (mK _).1 hs
    rcases p2 σ hσ with ⟨τ, hτ, rfl⟩ | ⟨j, hj⟩
    · refine .inl fun w hw => ?_
      obtain ⟨u, hu, q⟩ := mem_image.1 (mem_coe.1 (e ▸ Set.mem_image_of_mem _ hw))
      have c : Cw (𝒢) (Pi.single u 1 : U → ℝ) := ⟨fun v => by by_cases q : v = u <;> simp [Pi.single_apply, q], by
        have s : supp (Pi.single u 1 : U → ℝ) = {u} := by ext v; simp [mem_supp, Pi.single_apply]
        rw [s]; exact D.down _ hτ _ (singleton_subset_iff.2 hu)⟩
      have := (D.fill _).2 ⟨_, c, rfl⟩
      have x : ∑ v, (Pi.single u 1 : U → ℝ) v • p v = p u := by simp [Pi.single_apply, ite_smul]
      show gen p r M w.1 ∈ _
      rw [x] at this; rw [← q]; exact this
    · exact .inr ⟨j, fun x hx => hj (e ▸ csub s x hx)⟩
  · intro j s hs h
    obtain ⟨τ, hτ, e, k⟩ := outs s hs fun w hw => (h w hw).1
    obtain ⟨A, hA, q⟩ := p5 j τ hτ fun u hu => by obtain ⟨w, hw, q⟩ := k u hu; exact q ▸ (h w hw).2
    refine ⟨A, hA, fun w hw => ?_⟩
    obtain ⟨u, hu, q'⟩ := mem_image.1 (mem_coe.1 (e ▸ Set.mem_image_of_mem _ hw))
    show gen p r M w.1 ∈ _; rw [← q']; exact q u hu
  · intro j A hA
    refine (mK _).2 ⟨_, p3 j A hA, ?_⟩
    rw [Set.image_insert_eq, Set.image_image, coe_insert, cl_coe, coe_empty, coe_empty, Set.image_empty, Set.image_empty, Set.union_empty, Set.union_empty]
  · intro j A
    refine (mK _).2 ⟨_, (p4 j A.1 A.2.1 A.2.2).1, ?_⟩
    rw [Set.image_insert_eq, Set.image_image, cl_coe, coe_empty, Set.image_empty, Set.union_empty, coe_singleton, Set.image_singleton, Set.union_singleton]
  · intro j A s hs h
    obtain ⟨τ, hτ, e, k⟩ := outs s hs fun w hw => tO A.2.1 (h w hw)
    refine (mK _).2 ⟨_, (p4 j A.1 A.2.1 A.2.2).2.1 τ hτ fun u hu => by obtain ⟨w, hw, q⟩ := k u hu; exact q ▸ h w hw, ?_⟩
    rw [Set.image_insert_eq, e, cl_coe, coe_empty, Set.image_empty, Set.empty_union, coe_singleton, Set.image_singleton, Set.union_singleton, coe_image]
  · intro j A a ha b hb ab s hs h
    have abF := cube_div.down _ A.2.1 _ (insert_subset ha (singleton_subset_iff.2 hb))
    obtain ⟨τ, hτ, e, k⟩ := outs s hs fun w hw => tO abF (h w hw)
    refine (mK _).2 ⟨_, ((p4 j A.1 A.2.1 A.2.2).2.2 a ha b hb ab).1 τ hτ fun u hu => by obtain ⟨w, hw, q⟩ := k u hu; exact q ▸ h w hw, ?_⟩
    rw [Set.image_insert_eq, Set.image_insert_eq, e, cl_coe, coe_singleton, Set.image_singleton, coe_singleton, Set.image_singleton, Set.union_singleton, Set.singleton_union, coe_image]
  · intro j A a ha b hb ab
    obtain ⟨u, hu, k⟩ := ((p4 j A.1 A.2.1 A.2.2).2.2 a ha b hb ab).2
    refine ⟨⟨.out u, sK _ k _ (by simp [cl])⟩, hu, (mK _).2 ⟨_, k, ?_⟩⟩
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, cl_coe, coe_insert, coe_singleton, coe_singleton, coe_singleton, Set.image_insert_eq, Set.image_singleton, Set.image_singleton, Set.image_singleton, Set.union_singleton, Set.union_singleton]
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr_right ⟨fun h => h.elim (fun h => .inr (.inl h)) fun h => h.elim (fun h => .inr (.inr h)) .inl, fun h => h.elim (fun h => .inr (.inr h)) fun h => h.elim .inl fun h => .inr (.inl h)⟩
  · intro w
    refine ⟨F0.ne _ w.2, ?_⟩
    obtain ⟨i, hi⟩ := w
    rcases i with u | j | ⟨j, a⟩ | ⟨j, A⟩
    · refine .inl ⟨u, ?_, rfl⟩
      obtain ⟨σ, hσ, e⟩ := (mK _).1 hi
      have : σ = ({u} : Finset U).image Nam.out := by rw [image_singleton]; exact (coe_eq_singleton.1 e.symm)
      exact (p1 _).1 (this ▸ hσ)
    · exact .inr ⟨.ctr j, rfl⟩
    · exact .inr ⟨.ver j a, rfl⟩
    · exact .inr ⟨.mid j A, rfl⟩
  · intro s hs
    obtain ⟨σ, hσ, e⟩ := (mK _).1 hs
    rcases p2 σ hσ with ⟨τ, hτ, rfl⟩ | ⟨j, hj⟩
    · refine .inr ⟨τ, hτ, ?_, fun k a ϑ μ S => small_sub ?_⟩
      · rw [show v = gen p r M ∘ Subtype.val from rfl, Set.image_comp, e, coe_image, ← Set.image_comp]; rfl
      · rw [e, coe_image]
        exact small_names (out_inj.injOn) (fun i _ => rfl) S
    · exact .inl ⟨j, fun x hx => hj (e ▸ csub s x hx)⟩

/-- **The constant fan exists, and its cones outside the cones over the doubled boxes are small.**

PRINTED: "We describe a constant complete simplicial fan. […] In the cones over the doubled boxes Υ_y is linear. All other cones are small if the edgewise subdivision is fine."

HAND PROOF: (a) to (e) of the first comment.

FIDELITY. `FirstFan` is the constant complete simplicial fan with the printed rule (see note 3 of `first_fans`). `M` is the list of the matrices `A_j^0`, invertible, and `dis` says that the cones over the doubled boxes meet pairwise in 0 only, as part (1) gives. The rays have lengths in `[1/a, a]`, and each cone of
dimension 4 is in the cone over a doubled box or is small in the sense of Step 10.f (`Small`) with the bounds `a`, `ϑ` and a diameter of at most `μ0`; `a` and `ϑ` do not depend on `μ0`. The word "edgewise" is in the proof only. No published theorem is assumed. -/
theorem const_fan [Nonempty J] {r : ℝ} (r0 : 0 < r) {M : J → M4} (dM : ∀ j, (M j).det ≠ 0) (dis : ∀ i j, i ≠ j → BoxCone (2 * r) (M i) ∩ BoxCone (2 * r) (M j) = {0}) :
    ∃ a ϑ : ℝ, 1 ≤ a ∧ 0 < ϑ ∧ ∀ μ0 : ℝ, 0 < μ0 → ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W),
      FirstFan r M K v ctr ver mid ∧ (∀ w, 1 / a ≤ ‖v w‖ ∧ ‖v w‖ ≤ a) ∧
        ∀ s ∈ K, Submodule.span ℝ (v '' s) = ⊤ → (∃ j, cone v s ⊆ BoxCone (2 * r) (M j)) ∨ PL.M6.Secant.Small 3 a ϑ μ0 v s := by
  have r2 : 0 < 2 * r := by linarith
  have hk : Module.finrank ℝ E4 = 3 + 1 := by simp
  obtain ⟨χ, hχ⟩ := sector
  obtain ⟨N, iF, iL, P, 𝒯, D0, cell0⟩ := arrangement_div (l := hyp χ (2 * r) M) (hyp_ess r0 dM χ)
  let 𝒪 : Set (Finset N) := {σ | σ ∈ 𝒯 ∧ ∀ j, ∃ i s, ∀ n ∈ σ, fct (2 * r) (M j) i s (P n) ≤ 0}
  have DO : CDiv P 𝒪 (Outside r M) := by
    refine ⟨⟨D0.empty, fun j => ⟨0, true, fun n hn => absurd hn (notMem_empty n)⟩⟩, fun A hA B hB => ⟨D0.down A hA.1 B hB, fun j => ?_⟩, fun w w' h h' => D0.inj w w' ⟨h.nn, h.tab.1⟩ ⟨h'.nn, h'.tab.1⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨i, s, k⟩ := hA.2 j; exact ⟨i, s, fun n hn => k n (hB hn)⟩
    · obtain ⟨w, hw, rfl⟩ := (D0.fill x).1 trivial
      obtain ⟨g, hg⟩ := cell0 _ hw.tab
      refine ⟨w, ⟨hw.nn, hw.tab, fun j => ?_⟩, rfl⟩
      obtain ⟨i, s, k⟩ := hx j
      exact ⟨i, s, fun n hn => parts_le (i := (j, Sum.inl (i, s))) hw.nn (fun n hn => hg n (mem_supp.2 hn)) k n (mem_supp.1 hn)⟩
    · rintro ⟨w, hw, rfl⟩ j
      obtain ⟨i, s, k⟩ := hw.tab.2 j
      refine ⟨i, s, ?_⟩
      rw [sum_form]
      refine Finset.sum_nonpos fun n _ => ?_
      by_cases q : w n = 0
      · rw [q, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hw.nn n) (k n (mem_supp.2 q))
  have li : ∀ τ ∈ 𝒪, LinearIndependent ℝ fun i : τ => P i := fun τ hτ => cw_li DO.down DO.inj hτ
  obtain ⟨a1, ϑ, h1, t0, H⟩ := small_cones (S := Unit) (P := fun _ => P) hk (fun w => continuous_const) DO.down fun _ => li
  obtain ⟨a2, h2, B⟩ := bounds fun x : Nam J Empty => gen (fun _ => 0) r M x
  refine ⟨max a1 a2, ϑ, h1.trans (le_max_left _ _), t0, fun μ0 m0 => ?_⟩
  obtain ⟨r1, H⟩ := H μ0 m0
  obtain ⟨H1, H2⟩ := H (r1 + 1) (Nat.le_succ _) (Nat.succ_pos _) ()
  have ρ0 : 0 < r1 + 1 := Nat.succ_pos _
  have cell : ∀ σ ∈ Edge 𝒪 (r1 + 1), ∃ g, ∀ u ∈ σ, SameCell (hyp χ (2 * r) M) g (place P u) := fun σ hσ => by
    obtain ⟨g, hg⟩ := cell0 _ hσ.1.1
    refine ⟨g, fun u hu => cell_sum (fun n => by positivity) fun n hn => hg n (mem_biUnion.2 ⟨u, hu, ?_⟩)⟩
    refine mem_filter.2 ⟨mem_univ _, fun q => hn ?_⟩
    rw [q]; simp
  obtain ⟨W, iW, K, v, ctr, ver, mid, F, n1, n2⟩ := total_fan r0 dM dis hχ (DO.edge ρ0) cell
  have mono : ∀ {a x : ℝ}, 1 ≤ a → a ≤ max a1 a2 → 1 / a ≤ x ∧ x ≤ a → 1 / max a1 a2 ≤ x ∧ x ≤ max a1 a2 := fun h k q => ⟨(one_div_le_one_div_of_le (by linarith) k).trans q.1, q.2.trans k⟩
  refine ⟨W, iW, K, v, ctr, ver, mid, F, fun w => ?_, fun s hs sp => (n2 s hs).imp id fun ⟨τ, hτ, e, S⟩ => ?_⟩
  · obtain ⟨nz, ⟨u, hu, q⟩ | ⟨x, q⟩⟩ := n1 w
    · rw [q]
      have := hu.1
      rw [singleton_biUnion] at this
      exact mono h1 (le_max_left _ _) (H1 u this)
    · have := B x (q ▸ nz)
      rw [q]; exact mono h2 (le_max_right _ _) this
  · rw [e] at sp
    have c := (card_of_span (edge_li li ρ0 hτ) sp).trans hk
    exact S _ _ _ _ (small_mono (by linarith) (le_max_left a1 a2) t0 le_rfl (H2 τ hτ c))

end constant

/-! ### The family of fans -/

section family

variable [LinearOrder CubeV] {S : Type} [TopologicalSpace S] [CompactSpace S] {J : Type} [Fintype J]

theorem cone_add {W : Type} [Fintype W] {u : W → E4} {s : Set W} {x x' : E4} (h : x ∈ cone u s) (h' : x' ∈ cone u s) : x + x' ∈ cone u s := by
  obtain ⟨w, w0, w1, rfl⟩ := h; obtain ⟨w', w0', w1', rfl⟩ := h'
  exact ⟨fun i => w i + w' i, fun i => add_nonneg (w0 i) (w0' i), fun i hi => by show w i + w' i = 0; rw [w1 i hi, w1' i hi, add_zero], by simp only [add_smul, Finset.sum_add_distrib]⟩

theorem cone_smul {W : Type} [Fintype W] {u : W → E4} {s : Set W} {x : E4} (h : x ∈ cone u s) {c : ℝ} (c0 : 0 ≤ c) : c • x ∈ cone u s := by
  obtain ⟨w, w0, w1, rfl⟩ := h
  exact ⟨fun i => c * w i, fun i => mul_nonneg c0 (w0 i), fun i hi => by show c * w i = 0; rw [w1 i hi, mul_zero], by simp only [Finset.smul_sum, smul_smul]⟩

theorem cone_sums {W ι : Type} [Fintype W] [Fintype ι] {u : W → E4} {s : Set W} {ζ : ι → ℝ} {f : ι → E4} (z0 : ∀ i, 0 ≤ ζ i) (h : ∀ i, ζ i ≠ 0 → f i ∈ cone u s) : ∑ i, ζ i • f i ∈ cone u s := by
  refine Finset.sum_induction _ (fun x => x ∈ cone u s) (fun _ _ => cone_add) ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩ fun i _ => ?_
  by_cases q : ζ i = 0
  · rw [q, zero_smul]; exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
  · exact cone_smul (h i q) (z0 i)

/-- a fan with the centre and the vertices of a box contains the cone over the box as a union of cones -/
theorem box_cones {W : Type} [Fintype W] {u : W → E4} {ρ : ℝ} (ρ0 : 0 < ρ) {M : M4} (dM : M.det ≠ 0) {c : W} {n : CubeV → W} (hc : u c = col M 0) (hn : ∀ a, u (n a) = boxPt ρ M (cubePt a)) :
    BoxCone ρ M = ⋃ X ∈ CubeT, cone u (insert c (n '' (X : Set CubeV))) := by
  have z0 : (0 : E4) ∈ Top ρ M ∅ := ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩
  have m1 : u c ∈ BoxCone ρ M := (box_union ρ0 dM _).2 ⟨∅, cube_div.empty, 1, zero_le_one, 0, z0, by rw [hc, one_smul, add_zero]⟩
  have m2 : ∀ a, u (n a) ∈ BoxCone ρ M := fun a => (box_union ρ0 dM _).2 ⟨{a}, cube_single a, 0, le_rfl, _, gen_cone (v := fun a => boxPt ρ M (cubePt a)) (i := a) (by simp), by rw [hn, zero_smul, zero_add]⟩
  ext x
  rw [Set.mem_iUnion₂]
  constructor
  · intro hx
    obtain ⟨X, hX, t, t0, z, hz, rfl⟩ := (box_union ρ0 dM x).1 hx
    obtain ⟨ζ, z0, s, rfl⟩ := cone_supp hz
    refine ⟨X, hX, cone_add (cone_smul (hc ▸ gen_cone (Set.mem_insert _ _)) t0) (cone_sums z0 fun a ha => ?_)⟩
    exact hn a ▸ gen_cone (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (s a (mem_supp.2 ha))))
  · rintro ⟨X, -, hx⟩
    obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
    refine (cone_fct dM ρ0 _).2 fun i s => ?_
    rw [map_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases q : w k = 0
    · rw [q, zero_mul]
    · refine mul_nonneg (w0 k) ((cone_fct dM ρ0 _).1 ?_ i s)
      rcases w1 k (mem_supp.2 q) with h | ⟨a, -, h⟩
      · rw [h]; exact m1
      · rw [← h]; exact m2 a

/--
**(2) A first family of fans.**

PRINTED. "(2) A first family of fans. Cut each square face of B into two triangles along the diagonal through its first vertex, for an order of the names of the vertices of B, and cut the faces of all boxes in the same way. We describe a constant complete simplicial fan. Outside the cones over the doubled boxes. Cut ℝ⁴ by the hyperplanes of all facets of these cones and by the linear hyperplanes that contain the centre of a doubled box and the chosen diagonal of one of its square faces. Divide the parts outside the cones over the doubled boxes into simplicial cones without new rays, by an order of the rays, and take a fine edgewise subdivision. It divides the boundary of each doubled box, and this division refines the chosen triangles. Inside the cone over a box B_j^0. Take the cones over the triangles of its boundary from its centre. Between B_j^0 and B̄_j^0. There is one frustum over each triangle of the boundary of B_j^0. Its inner triangle is not divided, and its outer triangle is divided already. Divide the side over each edge e of the inner triangle from the first vertex of e, with the given division of the outer edge, and then divide the frustum from the mean of its vertices. In the cones over the doubled boxes Υ_y is linear. All other cones are small if the edgewise subdivision is fine. So Step 10.f gives a family of complete fans with one table, and on the cones over the boxes B_j^0 its map is Υ_y. So these fans contain the cones over the boxes B_j(y) as unions of cones, with the chosen triangles on the boundary, and in (3) we replace the cones inside them."

HAND PROOF. Parts (a) to (e) of the first comment of this file.

FIDELITY.
1. `CubeV` is the set of the names of the 8 vertices of `B = [-1,1]³`, with an arbitrary linear order. `CubeT` is the table of the boundary of `B` with each square cut from its first vertex, so its sets of three names are the 12 chosen triangles. One table serves for all boxes.
2. `A0 j` is `A_j^0 = (x_j^0 | N_j^0)`, `A j y` is `A_j(y) = (c_j | N_j)`. `BoxCone r (A0 j)` is the cone over `B_j^0`, `BoxCone (2 * r) (A0 j)` the cone over `B̄_j^0`, `BoxCone r (A j y)` the cone over `B_j(y)`. The hypotheses `d0`, `dA`, `r0`, `dis`, `hΥ`, `near` are the conclusions of part (1), the theorem `boxes`. `start_fans` has only the homotopy as a hypothesis.
3. `FirstFan` is the constant complete simplicial fan with the printed rule: `inside`; `inner`, `outer`, `side`, `last` (the frustum from its mean, over the inner triangle, over the divided outer triangle, and over the side, which is divided from the first vertex of the edge; `last` is the triangle over the edge from the second vertex to its outer copy); `refines` (the division of the boundary of the doubled box refines the chosen triangles); `parts` (each cone is outside, or in the cone over one doubled box).
4. The way in which the outside is divided (hyperplanes, an order of the rays, edgewise subdivision) and the word "small" are in the proof and in the steps `arrangement_div`, `total`, `const_fan`, and not in this statement: only their result is used later. `const_fan` states the smallness, with the condition of Step 10.f. The proof uses the printed hyperplanes and further linear hyperplanes through the centres (through the faces of the chosen triangles). This only divides further.
5. "A family of complete fans with one table": for each `y` the vectors `Υ_y(v_w)` with the constant table `K` are a complete fan, and they are continuous in `y`. `g` is the map of Step 10.f.
6. "These fans contain the cones over the boxes `B_j(y)` as unions of cones, with the chosen triangles on the boundary": the last conjunct, together with the images of the centre and of the vertices.
7. The index set of the boxes is finite and not empty; in the paper it is `{1, …, m}`.
8. No published theorem is a hypothesis.
-/
theorem first_fans [Nonempty J] {A0 : J → M4} (d0 : ∀ j, (A0 j).det ≠ 0) {A : J → S → M4} (dA : ∀ j y, (A j y).det ≠ 0) {r : ℝ} (r0 : 0 < r)
    (dis : ∀ i j, i ≠ j → BoxCone (2 * r) (A0 i) ∩ BoxCone (2 * r) (A0 j) = {0}) {Υ : S → E4 ≃ₜ E4} (hΥ : PL.M6.Motion.IsMotion Υ)
    (near : ∃ w : ℝ, 0 < w ∧ ∀ y j x, x ≠ 0 → Metric.infDist x (BoxCone (2 * r) (A0 j)) ^ 2 ≤ w * ‖x‖ ^ 2 → Υ y x = lin (A j y * (A0 j)⁻¹) x) :
    ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W),
      FirstFan r A0 K v ctr ver mid ∧ (∀ w, Continuous fun y => Υ y (v w)) ∧
        ∀ y, ∃ g : E4 ≃ₜ E4, (∀ s ∈ K, ∃ L : E4 →ₗ[ℝ] E4, ∀ x ∈ cone v s, g x = L x) ∧ (∀ w, g (v w) = Υ y (v w)) ∧
          (∀ j, ∀ x ∈ BoxCone r (A0 j), g x = Υ y x) ∧
          PL.M6.Secant.IsFan (fun w => Υ y (v w)) K ∧ (∀ s ∈ K, g '' cone v s = cone (fun w => Υ y (v w)) s) ∧
          ∀ j, Υ y (v (ctr j)) = col (A j y) 0 ∧ (∀ a, Υ y (v (ver j a)) = boxPt r (A j y) (cubePt a)) ∧
            BoxCone r (A j y) = ⋃ X ∈ CubeT, cone (fun w => Υ y (v w)) (insert (ctr j) (ver j '' (X : Set CubeV))) := by
  have r2 : 0 < 2 * r := by linarith
  have hk : Module.finrank ℝ E4 = 3 + 1 := by simp
  have Lin : ∀ y j, ∀ x ∈ BoxCone (2 * r) (A0 j), Υ y x = lin (A j y * (A0 j)⁻¹) x := fun y j x hx => by
    by_cases q : x = 0
    · have h0 : Υ y 0 = 0 := by simpa using hΥ.hom y 0 0 le_rfl
      rw [q, h0, map_zero]
    · obtain ⟨w, w0, h⟩ := near
      refine h y j x q ?_
      rw [Metric.infDist_zero_of_mem hx, zero_pow two_ne_zero]; exact mul_nonneg w0.le (sq_nonneg _)
  have sub : ∀ j, BoxCone r (A0 j) ⊆ BoxCone (2 * r) (A0 j) := fun j x hx => by
    obtain ⟨τ, ζ, hζ, l, e⟩ := (cone_bp (d0 j) r0 x).1 hx
    refine (cone_bp (d0 j) r2 x).2 ⟨τ, ζ, hζ, ?_, e⟩
    have := Finset.sum_nonneg fun a (_ : a ∈ univ) => hζ.nn a
    linarith
  have im : ∀ y j z ρ, lin (A j y * (A0 j)⁻¹) (boxPt ρ (A0 j) z) = boxPt ρ (A j y) z := fun y j z ρ => by
    rw [← lin_slic, lin_mul, inv_lin (d0 j), lin_slic]
  have im0 : ∀ y j, lin (A j y * (A0 j)⁻¹) (col (A0 j) 0) = col (A j y) 0 := fun y j => by
    have := im y j 0 0
    simpa [boxPt] using this
  obtain ⟨a, ϑ, a1, t0, H⟩ := const_fan r0 d0 dis
  obtain ⟨μ0, m0, G⟩ := PL.M6.Secant.secant hk hΥ a1 t0
  obtain ⟨W, iW, K, v, ctr, ver, mid, F, n1, n2⟩ := H μ0 m0
  refine ⟨W, iW, K, v, ctr, ver, mid, F, fun w => hΥ.ct.comp (Continuous.prodMk continuous_id continuous_const), fun y => ?_⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := G W K (fun _ => v) (fun _ => F.fan) (fun _ => n1) (fun y s hs sp => (n2 s hs sp).imp (fun ⟨j, hj⟩ => ⟨(lin (A j y * (A0 j)⁻¹) : E4 →ₗ[ℝ] E4), fun x hx => Lin y j x (hj hx)⟩) id) y
  have B0 := fun j => box_cones r0 (d0 j) (F.v_ctr j) (F.v_ver j)
  have c1 : ∀ j, v (ctr j) ∈ BoxCone r (A0 j) := fun j => by
    rw [B0 j, Set.mem_iUnion₂]; exact ⟨∅, cube_div.empty, gen_cone (Set.mem_insert _ _)⟩
  have c2 : ∀ j a, v (ver j a) ∈ BoxCone r (A0 j) := fun j a => by
    rw [B0 j, Set.mem_iUnion₂]; exact ⟨{a}, cube_single a, gen_cone (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (by simp)))⟩
  have e1 : ∀ j, Υ y (v (ctr j)) = col (A j y) 0 := fun j => by rw [Lin y j _ (sub j (c1 j)), F.v_ctr, im0]
  have e2 : ∀ j a, Υ y (v (ver j a)) = boxPt r (A j y) (cubePt a) := fun j a => by rw [Lin y j _ (sub j (c2 j a)), F.v_ver, im]
  refine ⟨g, g1, fun w => g2 w (F.used w), fun j x hx => ?_, g3, g4, fun j => ⟨e1 j, e2 j, box_cones r0 (dA j y) (e1 j) (e2 j)⟩⟩
  rw [B0 j, Set.mem_iUnion₂] at hx
  obtain ⟨X, hX, hx⟩ := hx
  obtain ⟨L, hL⟩ := g1 _ (F.inside j X hX)
  have hx2 : x ∈ BoxCone r (A0 j) := by rw [B0 j, Set.mem_iUnion₂]; exact ⟨X, hX, hx⟩
  rw [hL x hx, Lin y j x (sub j hx2)]
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul]
  by_cases q : w k = 0
  · rw [q, zero_smul, zero_smul]
  · have hk := w1 k (mem_supp.2 q)
    rw [← hL _ (gen_cone hk), g2 k (F.used k)]
    congr 1
    rcases hk with h | ⟨b, -, h⟩
    · rw [h]; exact Lin y j _ (sub j (c1 j))
    · rw [← h]; exact Lin y j _ (sub j (c2 j b))

/--
**(1) and (2) together**, with the homotopy as the only hypothesis.

PRINTED. The words of `boxes` and of `first_fans`: "The homotopy of Ω = (A_j) to a constant gives ... a constant r > 0 ... homeomorphisms Υ_y that ... take the box B_j^0 = x_j^0 + r N_j^0 B to the box B_j(y) = c_j + r N_j B" and "So Step 10.f gives a family of complete fans with one table, and on the cones over the boxes B_j^0 its map is Υ_y. So these fans contain the cones over the boxes B_j(y) as unions of cones, with the chosen triangles on the boundary".

HAND PROOF. Put the conclusions of `boxes` into `first_fans`. The determinants of the end matrices are not 0, because they are values of the paths.

FIDELITY. The notes of `boxes` and `first_fans` apply. `S` is compact and not empty. The hypothesis is the definition `HomotopicToOneConstant` of the folder. Nothing is weakened.
-/
theorem start_fans [Nonempty S] {j0 : J} {A : J → S → M4} (h : MarkedFacets.Challenge.HomotopicToOneConstant j0 (MarkedFacets.Challenge.ContinuousFunctions (unitInterval × S)) A) :
    ∃ (A0 : J → M4) (r : ℝ) (Υ : S → E4 ≃ₜ E4), (∀ j, (A0 j).det ≠ 0) ∧ 0 < r ∧ PL.M6.Motion.IsMotion Υ ∧ (∀ y j, Υ y '' Box r (A0 j) = Box r (A j y)) ∧
      ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (v : W → E4) (ctr : J → W) (ver : J → CubeV → W) (mid : J → Tri → W),
        FirstFan r A0 K v ctr ver mid ∧ (∀ w, Continuous fun y => Υ y (v w)) ∧
          ∀ y, ∃ g : E4 ≃ₜ E4, (∀ s ∈ K, ∃ L : E4 →ₗ[ℝ] E4, ∀ x ∈ cone v s, g x = L x) ∧ (∀ w, g (v w) = Υ y (v w)) ∧
            (∀ j, ∀ x ∈ BoxCone r (A0 j), g x = Υ y x) ∧
            PL.M6.Secant.IsFan (fun w => Υ y (v w)) K ∧ (∀ s ∈ K, g '' cone v s = cone (fun w => Υ y (v w)) s) ∧
            ∀ j, Υ y (v (ctr j)) = col (A j y) 0 ∧ (∀ a, Υ y (v (ver j a)) = boxPt r (A j y) (cubePt a)) ∧
              BoxCone r (A j y) = ⋃ X ∈ CubeT, cone (fun w => Υ y (v w)) (insert (ctr j) (ver j '' (X : Set CubeV))) := by
  have : Nonempty J := ⟨j0⟩
  obtain ⟨A0, P, r, Υ, -, dP, P0, P1, -, r0, dis, hΥ, near, b1, -⟩ := boxes h
  have y0 := Classical.arbitrary S
  have d0 : ∀ j, (A0 j).det ≠ 0 := fun j => P0 j y0 ▸ dP j _
  have dA : ∀ j y, (A j y).det ≠ 0 := fun j y => P1 j y ▸ dP j _
  exact ⟨A0, r, Υ, d0, r0, hΥ, b1, first_fans d0 dA r0 (fun i j ij => by have := dis (0, y0) i j ij; rwa [P0, P0] at this) hΥ near⟩

end family

end MarkedFacets.Remarks.Fans
