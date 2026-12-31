/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.Enlarge
public import Library.MarkedFacesEveryDim.Leaf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Steps 12.g, 12.j and 12.k: prescribed heights, enlargement, a body cone in a cell

Dictionary. "tame" = a function in a class `F` with `FunCls F`; `S` is any type, `V = R^n` with `2 ≤ n`.
A body cone is the cone over a family `x y v` of generators; "one lattice" = `OneT F x` (one face table,
pointed, one generator on each extreme ray). "compatible" = `Gd F q`: cells listed by `q j` without
repetition (`Lst`), pairwise without a common ray (`Mrk`), of a fan with one table (`TFan`) with a
strictly convex function (`PLf`, `SC`). "interior point of the cone over x" = `Ins x p`.
"D ~ D' for h" = `Slab F h D D'` together with `h` tame and positive on both cones outside 0.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `step_heights` SAME, `step_enlargement` SAME. `step_cone_in_cell` and `step_cones_in_cells` are WEAKER, each alone (one cone; several cones); together they have every clause of Step 12.k.
-/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca PT4.Cb PT4.Dg

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MarkedFacets.ConeSteps

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ}

/-- p is in the cone over the generators x -/
def InCone {V : Type} [Fintype V] (x : V → EV n) (p : EV n) : Prop :=
  ∃ b : V → ℝ, (∀ v, 0 ≤ b v) ∧ p = ∑ v, b v • x v

/-- The printed words "`λ_j > 0` and `λ_j > λ_i (i ≠ j)` on `C_j \ {0}`": the forms separate the cones -/
def Separate {J : Type} {U : J → Type} [∀ j, Fintype (U j)] (q : S → ∀ j, U j → EV n) (lam : J → S → EV n) : Prop :=
  ∀ y j p, p ≠ 0 → InCone (q y j) p → 0 < lam j y ⬝ᵥ p ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ p < lam j y ⬝ᵥ p

/-- The printed words "relatively simplicial": the marked rays of each cell `A` are the rays of a face of ONE marked
cell (possibly none), and the unmarked generators of `A` are independent modulo the span of that face -/
def RelSimp {W J : Type} [Fintype W] (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) : Prop :=
  ∀ A ∈ C, ∃ j0, (∀ j, ∀ w ∈ A, w ∈ c j → w ∈ c j0) ∧
    (∀ y, ∃ m : EV n, ∀ w ∈ c j0, 0 ≤ m ⬝ᵥ v y w ∧ (m ⬝ᵥ v y w = 0 ↔ w ∈ A)) ∧
    ∀ y (b : W → ℝ), (∀ w, b w ≠ 0 → w ∈ A ∧ w ∉ c j0) →
      ∑ w, b w • v y w ∈ Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ c j0}) → ∀ w, b w = 0

/-- A generator is in its cone. Hand proof: take the coefficient 1 at it and 0 at the others. -/
theorem cone_gen {V : Type} [Fintype V] (x : V → EV n) (v : V) : InCone x (x v) := by
  classical
  refine ⟨fun u => if u = v then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul]

/-- If p ≠ 0 is a sum with coefficients b_v ≥ 0 and m is positive at each generator with b_v ≠ 0, then m(p) > 0. Hand proof: some b_v is not 0, all terms b_v m(x_v) are ≥ 0, and this one is positive. -/
theorem sum_dot_pos {V : Type} [Fintype V] (x : V → EV n) (m p : EV n) (b : V → ℝ) (b0 : ∀ v, 0 ≤ b v)
    (hp : p = ∑ v, b v • x v) (p0 : p ≠ 0) (h : ∀ v, b v ≠ 0 → 0 < m ⬝ᵥ x v) : 0 < m ⬝ᵥ p := by
  have : ∃ v, b v ≠ 0 := by
    by_contra k
    push Not at k
    exact p0 (by rw [hp]; exact Finset.sum_eq_zero fun v _ => by rw [k v, zero_smul])
  obtain ⟨v, hv⟩ := this
  rw [hp, dotProduct_sum]
  refine Finset.sum_pos' (fun u _ => ?_) ⟨v, mem_univ _, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul]
    by_cases k : b u = 0
    · rw [k, zero_mul]
    · exact mul_nonneg (b0 u) (h u k).le
  · rw [dotProduct_smul, smul_eq_mul]
    exact mul_pos (lt_of_le_of_ne (b0 v) hv.symm) (h v hv)

/-- A form that is positive at the generators is positive on the cone outside 0. Hand proof: `sum_dot_pos`. -/
theorem cone_pos {V : Type} [Fintype V] {x : V → EV n} {m p : EV n} (h : ∀ v, 0 < m ⬝ᵥ x v) (hp : InCone x p)
    (p0 : p ≠ 0) : 0 < m ⬝ᵥ p := by
  obtain ⟨b, b0, e⟩ := hp
  exact sum_dot_pos x m p b b0 e p0 fun v _ => h v

/-- on nonzero generators the printed separation is the condition (P) -/
theorem sep_iff {J : Type} {U : J → Type} [∀ j, Fintype (U j)] {q : S → ∀ j, U j → EV n} {lam : J → S → EV n}
    (nz : ∀ y j u, q y j u ≠ 0) : Separate q lam ↔ ∀ y, Pp (q y) fun j => lam j y := by
  constructor
  · intro h y j u
    exact h y j _ (nz y j u) (cone_gen _ u)
  · intro h y j p p0 hp
    refine ⟨cone_pos (fun u => (h y j u).1) hp p0, fun i hi => ?_⟩
    have := cone_pos (m := lam j y - lam i y) (fun u => by rw [sub_dotProduct]; exact sub_pos.2 ((h y j u).2 i hi)) hp p0
    rw [sub_dotProduct] at this
    exact sub_pos.1 this

/-- the generators of a body cone are not 0 -/
theorem body_nz {V : Type} [Fintype V] {x : S → V → EV n} (O : OneT F x) (y : S) (v : V) : x y v ≠ 0 := by
  obtain ⟨Φ, _, m, Z, H⟩ := O
  obtain ⟨l, hl⟩ := (H.pol y).pos
  intro h
  have := hl v
  rw [h, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- the generators of compatible body cones are not 0 -/
theorem gd_nz {J : Type} {U : J → Type} [∀ j, Fintype (U j)] {q : S → ∀ j, U j → EV n} (G : Gd F q) (y : S) (j : J) (u : U j) :
    q y j u ≠ 0 := by
  obtain ⟨W, _, _, v, C, g, c, T, -, -, M, L⟩ := G
  obtain ⟨e, -, e2, e3⟩ := L j
  have me : e u ∈ c j := e2 ▸ Finset.mem_image_of_mem _ (mem_univ _)
  obtain ⟨Φ, _, m, Z, H⟩ := T.cell (c j) (M.1 j)
  obtain ⟨l, hl⟩ := (H.pol y).pos
  intro h
  have := hl ⟨e u, me⟩
  dsimp only at this
  have e4 : v y (e u) = q y j u := e3 y u
  rw [e4, h, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- the marked cells of a relatively simplicial fan in the sense of `CSi` satisfy the printed definition -/
theorem relSimp_of_CSi {W J : Type} [Fintype W] [DecidableEq W] [Nonempty J] {v : S → W → EV n} {C : Finset (Finset W)}
    {c : J → Finset W} (T : TFan F v C) (M : Mrk C c) (K : CSi v C c) : RelSimp v C c := by
  classical
  intro A hA
  have ex : ∃ j0, ∀ j, ∀ w ∈ A, w ∈ c j → w ∈ c j0 := by
    by_cases h : ∃ j, ∃ w ∈ A, w ∈ c j
    · obtain ⟨j0, w0, h0, h1⟩ := h
      refine ⟨j0, fun j w hw hj => ?_⟩
      rw [← (K A hA).1 j j0 w hw hj w0 h0 h1]; exact hj
    · exact ⟨Classical.arbitrary J, fun j w hw hj => absurd ⟨j, w, hw, hj⟩ h⟩
  obtain ⟨j0, h0⟩ := ex
  refine ⟨j0, h0, fun y => T.fac y (c j0) (M.1 j0) A hA, fun y b hb hs => ?_⟩
  have rep : ∀ z ∈ Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ c j0}), ∃ d : W → ℝ,
      (∀ w, d w ≠ 0 → w ∈ A ∧ w ∈ c j0) ∧ z = ∑ w, d w • v y w := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      refine ⟨fun u => if u = w then 1 else 0, fun u hu => ?_, by simp [ite_smul]⟩
      by_cases k : u = w
      · rw [k]; exact hw
      · exact absurd (ite_eq_right k) hu
    | zero => exact ⟨0, fun w h => absurd rfl h, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨d, d1, d2⟩ := iha
      obtain ⟨e, e1, e2⟩ := ihb
      refine ⟨d + e, fun w h => ?_, by simp [add_smul, Finset.sum_add_distrib, d2, e2]⟩
      by_cases k : d w = 0
      · exact e1 w fun k' => h (by simp [k, k'])
      · exact d1 w k
    | smul t a _ ih =>
      obtain ⟨d, d1, d2⟩ := ih
      refine ⟨t • d, fun w h => d1 w fun k => h (by simp [k]), by simp [d2, Finset.smul_sum, smul_smul]⟩
  obtain ⟨d, d1, d2⟩ := rep _ hs
  have zero := (K A hA).2 y (b - d) (fun w h => by
    by_cases k : b w = 0
    · exact (d1 w fun k' => h (by simp [k, k'])).1
    · exact (hb w k).1) (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; rw [d2, sub_self])
  intro w
  by_contra k
  have un : ∀ j, w ∉ c j := fun j hj => (hb w k).2 (h0 j w (hb w k).1 hj)
  have dz : d w = 0 := by
    by_contra k'
    exact (hb w k).2 (d1 w k').2
  have := zero w un
  rw [Pi.sub_apply, dz, sub_zero] at this
  exact k this

/-- **Step (prescribed heights).** Printed: "Let `C_1,…,C_k`, `k≥1`, be compatible, and let `λ_1,…,λ_k` separate them.
Then there are a relatively simplicial fan with one table and with the marked cells `C_j`, and a strictly convex function
`f` on it with `f>0` outside `0` and `f=λ_j` on `C_j` for all `j`."

Hand proof. The generators of compatible cones are not 0, so separation on `C_j \ {0}` gives (P) on the generators;
`heightsN` gives the fan and `f`. `f > 0` outside 0: a point `p ≠ 0` of a cell is a nonnegative nonzero combination of
its rays, and `f > 0` on the rays. Relatively simplicial: the form `CSi` (rays of one marked cell only; unmarked rays
independent modulo the marked ones) gives the printed definition, the face being the common face of the two cells.

Fidelity. `k ≥ 1` is `Nonempty J`. `V = R^n` with `2 ≤ n` (the step is used with `d ≥ 4`). `S` is any set and "tame" is
any class with `FunCls`; `S` closed semialgebraic with the tame functions is one case. `f = λ_j on C_j` is stated as
equality of the linear forms. -/
theorem step_heights (hn : 2 ≤ n) (hF : FunCls F) {J : Type} [Fintype J] [Nonempty J] {U : J → Type} [∀ j, Fintype (U j)]
    (q : S → ∀ j, U j → EV n) (lam : J → S → EV n) (compat : Gd F q) (tame : ∀ j, CV F (lam j)) (sep : Separate q lam) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (v : S → W → EV n) (C : Finset (Finset W)) (f : S → Finset W → EV n)
      (c : J → Finset W),
      TFan F v C ∧ Mrk C c ∧ (∀ j, Lst v (c j) fun y => q y j) ∧ RelSimp v C c ∧ PLf F v C f ∧ SC v C f ∧
      (∀ y, ∀ A ∈ C, ∀ p, p ≠ 0 → InS (v y) A p → 0 < f y A ⬝ᵥ p) ∧ ∀ y j, f y (c j) = lam j y := by
  have P := (sep_iff (gd_nz compat)).1 sep
  obtain ⟨W, i1, i2, v, C, f, c, T, Pl, X, M, L, K, e, pos⟩ := heightsN hn S F hF J U q lam compat tame P
  refine ⟨W, i1, i2, v, C, f, c, T, M, L, relSimp_of_CSi T M K, Pl, X, fun y A hA p p0 hp => ?_, e⟩
  obtain ⟨b, b0, bs, be⟩ := hp
  exact sum_dot_pos (v y) _ p b b0 be p0 fun w h => pos y A hA w (bs w h)

/-- **Step (enlargement).** Printed: "Let `C_1,…,C_k` be compatible, and let `λ_1,…,λ_k` separate them. Fix an index `i`
and tame vectors `w_1,…,w_r` with `λ_i(w_a)>0` and `λ_i(w_a)>λ_j(w_a)` for all `a` and all `j≠i`. Let finitely many tame
forms `μ` and tame vectors `x` be given. Then there are compatible body cones `C'_1,…,C'_k` such that (a) `C_j ~ C'_j`
for the form `λ_j`, for each `j`; (b) if one of the given forms `μ` is positive on `C_j\{0}`, and for `j=i` also at all
`w_a`, then `μ>0` on `C'_j\{0}`; and `λ_1,…,λ_k` separate the `C'_j`; (c) if one of the given vectors `x` is an interior
point of `C_j`, `j≠i`, then it is an interior point of `C'_j`; (d) if one of the given vectors `x` is a combination of all
generators of `C_i` and of `w_1,…,w_r` with positive tame coefficients, then it is an interior point of `C'_i`."

Hand proof. Apply `enlargeN` with the given forms together with all `λ_j` (index `(j,j)`) and `λ_j - λ_l` (index `(j,l)`).
These are positive on the generators of `C_j` by (P) and, for `j = i`, at all `w_a`; so they are positive on the
generators of `C'_j`, which is (P) for `C'`, hence separation on `C'_j \ {0}`. The same positivity of `λ_j` on the
generators of `C_j`, `C'_j` is the positivity part of "~". For (b): positivity on `C_j\{0}` and on generators agree.

Fidelity. `i` is `i0`, the `w_a` are `w r` (`r : R`), the forms are `μ a` (`a : M`), the vectors are `x b` (`b : B`).
`V = R^n`, `2 ≤ n`; `S` any set, "tame" any class with `FunCls`. "interior point" is `Ins`. "`C_j ~ C'_j` for `λ_j`" is
`Slab` with `λ_j` positive on both cones outside 0. The body cone property of `C'_j` is part of `Gd F q'`. -/
theorem step_enlargement (hn : 2 ≤ n) (hF : FunCls F) {J : Type} [Fintype J] {U : J → Type} [∀ j, Fintype (U j)]
    (q : S → ∀ j, U j → EV n) (lam : J → S → EV n) (compat : Gd F q) (tame : ∀ j, CV F (lam j)) (sep : Separate q lam)
    (i0 : J) {R : Type} [Fintype R] (w : S → R → EV n) (wt : ∀ r, CV F fun y => w y r)
    (wpos : ∀ y r, 0 < lam i0 y ⬝ᵥ w y r ∧ ∀ j, j ≠ i0 → lam j y ⬝ᵥ w y r < lam i0 y ⬝ᵥ w y r)
    {M : Type} [Fintype M] (μ : M → S → EV n) (μt : ∀ a, CV F (μ a))
    {B : Type} [Fintype B] (x : B → S → EV n) (xt : ∀ b, CV F (x b)) :
    ∃ (U' : J → Type) (_ : ∀ j, Fintype (U' j)) (q' : S → ∀ j, U' j → EV n), Gd F q' ∧
      (∀ j, Slab F (lam j) (fun y => q y j) (fun y => q' y j) ∧
        (∀ y p, p ≠ 0 → InCone (q y j) p → 0 < lam j y ⬝ᵥ p) ∧ (∀ y p, p ≠ 0 → InCone (q' y j) p → 0 < lam j y ⬝ᵥ p)) ∧
      (∀ a j, (∀ y p, p ≠ 0 → InCone (q y j) p → 0 < μ a y ⬝ᵥ p) → (j = i0 → ∀ y r, 0 < μ a y ⬝ᵥ w y r) →
        ∀ y p, p ≠ 0 → InCone (q' y j) p → 0 < μ a y ⬝ᵥ p) ∧
      Separate q' lam ∧
      (∀ b j, j ≠ i0 → (∀ y, Ins (q y j) (x b y)) → ∀ y, Ins (q' y j) (x b y)) ∧
      ∀ b, (∃ (β : S → U i0 → ℝ) (γ : S → R → ℝ), (∀ u, (fun y => β y u) ∈ F) ∧ (∀ r, (fun y => γ y r) ∈ F) ∧
          (∀ y u, 0 < β y u) ∧ (∀ y r, 0 < γ y r) ∧ ∀ y, x b y = ∑ u, β y u • q y i0 u + ∑ r, γ y r • w y r) →
        ∀ y, Ins (q' y i0) (x b y) := by
  classical
  have nz := gd_nz compat
  have P := (sep_iff nz).1 sep
  let ν : J × J → S → EV n := fun k y => if k.2 = k.1 then lam k.1 y else lam k.1 y - lam k.2 y
  have νt : ∀ k, CV F (ν k) := fun k => by
    by_cases h : k.2 = k.1
    · have : ν k = lam k.1 := funext fun y => ite_eq_left h
      rw [this]; exact tame _
    · have : ν k = fun y => lam k.1 y - lam k.2 y := funext fun y => ite_eq_right h
      rw [this]; exact (tame _).sub hF (tame _)
  have νP : ∀ (j : J) (z : EV n) (y : S), (0 < lam j y ⬝ᵥ z ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ z < lam j y ⬝ᵥ z) ↔
      ∀ i, 0 < ν (j, i) y ⬝ᵥ z := fun j z y => by
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases h : i = j
      · show 0 < (if i = j then _ else _) ⬝ᵥ z
        rw [ite_eq_left h]; exact h1
      · show 0 < (if i = j then _ else _) ⬝ᵥ z
        rw [ite_eq_right h, sub_dotProduct]; exact sub_pos.2 (h2 i h)
    · intro h
      refine ⟨by have := h j; simpa [ν] using this, fun i hi => ?_⟩
      have := h i
      simp only [ν] at this
      rw [ite_eq_right hi, sub_dotProduct] at this
      exact sub_pos.1 this
  obtain ⟨U', i', q', g, sl, k1, k2, k3⟩ := enlargeN hn S F hF J U q lam i0 R w (M ⊕ (J × J)) (Sum.elim μ ν) B x
    compat tame P wt wpos (fun a => by cases a; exacts [μt _, νt _]) xt
  have P' : ∀ y, Pp (q' y) fun j => lam j y := fun y j u => (νP j _ y).2 fun i =>
    k1 (.inr (j, i)) j (fun y u => (νP j _ y).1 (P y j u) i) (fun h y r => by subst h; exact (νP j _ y).1 (wpos y r) i) y u
  have nz' := gd_nz g
  have sep' := (sep_iff nz').2 P'
  refine ⟨U', i', q', g, fun j => ⟨sl j, fun y p p0 hp => (sep y j p p0 hp).1, fun y p p0 hp => (sep' y j p p0 hp).1⟩,
    fun a j h1 h2 y p p0 hp => ?_, sep', k2, k3⟩
  exact cone_pos (k1 (.inl a) j (fun y u => h1 y _ (nz y j u) (cone_gen _ u)) h2 y) hp p0

/-- **Step (a body cone in a cell), first statement.** Printed: "Let `C` be a cell of a fan with one table that has a
strictly convex function, let `C^*` be a body cone with `C^*\{0}` in the interior of `C`, and let `C~C^*` for a form `h`.
Then there is a fan with one table and with a strictly convex function that has `C^*` as a cell and also each cell of the
given fan other than `C`."

Hand proof. The generators of the body cone `C^*` are not 0, so they are interior points of `C`; this and the slab are
the hypothesis of `leafFN`, which gives the fan.

Fidelity. `C` is the cell `A0`, `C^*` is the cone over `x'`. `V = R^n`, `2 ≤ n`; `S` any set, "tame" any class with
`FunCls`. "interior of `C`" is `Ins`. "`C~C^*` for a form `h`" is: `h` tame, positive on `C\{0}` and `C^*\{0}`, and a
`Slab`. "has the cell" means: the old rays are renamed by an injective `ι` and keep their vectors, each cell `A ≠ A0`
is `A.image ι`, and a cell `A1` without old rays is listed by `x'`. -/
theorem step_cone_in_cell (hn : 2 ≤ n) (hF : FunCls F) {W : Type} [Fintype W] [DecidableEq W] {v : S → W → EV n}
    {C : Finset (Finset W)} {g : S → Finset W → EV n} (T : TFan F v C) (Pl : PLf F v C g) (X : SC v C g)
    {A0 : Finset W} (hA : A0 ∈ C) {V' : Type} [Fintype V'] {x' : S → V' → EV n} (body : OneT F x')
    (inside : ∀ y p, p ≠ 0 → InCone (x' y) p → Ins (fun w : {w // w ∈ A0} => v y w.1) p)
    (h : S → EV n) (ht : CV F h) (hC : ∀ y p, p ≠ 0 → InS (v y) A0 p → 0 < h y ⬝ᵥ p)
    (hC' : ∀ y p, p ≠ 0 → InCone (x' y) p → 0 < h y ⬝ᵥ p)
    (sim : Slab F h (fun y (w : {w // w ∈ A0}) => v y w.1) x') :
    ∃ (W' : Type) (_ : Fintype W') (_ : DecidableEq W') (v' : S → W' → EV n) (C' : Finset (Finset W'))
      (g' : S → Finset W' → EV n) (ι : W → W') (A1 : Finset W'),
      TFan F v' C' ∧ PLf F v' C' g' ∧ SC v' C' g' ∧ Function.Injective ι ∧ (∀ y w, v' y (ι w) = v y w) ∧
      (∀ A ∈ C, A ≠ A0 → A.image ι ∈ C') ∧ A1 ∈ C' ∧ (∀ w, ι w ∉ A1) ∧ Lst v' A1 x' := by
  classical
  have vnz : ∀ y, ∀ w : {w // w ∈ A0}, v y w.1 ≠ 0 := fun y w => by
    obtain ⟨Φ, _, m, Z, H⟩ := T.cell A0 hA
    obtain ⟨l, hl⟩ := (H.pol y).pos
    intro e
    have : 0 < l ⬝ᵥ v y w.1 := hl w
    rw [e, dotProduct_zero] at this
    exact lt_irrefl _ this
  have inS : ∀ y, ∀ w : {w // w ∈ A0}, InS (v y) A0 (v y w.1) := fun y w => by
    refine ⟨fun u => if u = w.1 then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, fun u hu => ?_, by simp [ite_smul]⟩
    by_cases k : u = w.1
    · rw [k]; exact w.2
    · exact absurd (ite_eq_right k) hu
  exact leafFN hn S F hF W v C g A0 V' x' T Pl X hA
    ⟨⟨h, ht, fun y w => hC y _ (vnz y w) (inS y w), sim⟩, fun y u => inside y _ (body_nz body y u) (cone_gen _ u)⟩

/-- **Step (a body cone in a cell), second statement.** Printed: "So if `C_1,…,C_k` are compatible, `C_j^*\{0}` is in the
interior of `C_j` and `C_j~C_j^*` for all `j`, then `C_1^*,…,C_k^*` are compatible."

Hand proof. All generators are not 0, so the interior and positivity conditions hold at the generators; this is the leaf
alternative of `leafN` for every `j`.

Fidelity. `C_j`, `C_j^*` are the cones over `q j`, `q' j`; `C_j^*` are body cones (`body`, "body cones" in the print).
The form `h` of "~" may depend on `j`. `V = R^n`, `2 ≤ n`; `S` any set, "tame" any class with `FunCls`. -/
theorem step_cones_in_cells (hn : 2 ≤ n) (hF : FunCls F) {J : Type} [Fintype J] {U U' : J → Type} [∀ j, Fintype (U j)]
    [∀ j, Fintype (U' j)] (q : S → ∀ j, U j → EV n) (q' : S → ∀ j, U' j → EV n) (compat : Gd F q)
    (body : ∀ j, OneT F fun y => q' y j)
    (inside : ∀ y j p, p ≠ 0 → InCone (q' y j) p → Ins (q y j) p)
    (sim : ∀ j, ∃ h : S → EV n, CV F h ∧ (∀ y p, p ≠ 0 → InCone (q y j) p → 0 < h y ⬝ᵥ p) ∧
      (∀ y p, p ≠ 0 → InCone (q' y j) p → 0 < h y ⬝ᵥ p) ∧ Slab F h (fun y => q y j) fun y => q' y j) :
    Gd F q' := by
  refine leafN hn S F hF J U U' q q' compat fun j => .inr ?_
  obtain ⟨h, ht, h1, -, sl⟩ := sim j
  exact ⟨⟨h, ht, fun y u => h1 y _ (gd_nz compat y j u) (cone_gen _ u), sl⟩,
    fun y u => inside y j _ (body_nz (body j) y u) (cone_gen _ u)⟩


end MarkedFacets.ConeSteps
