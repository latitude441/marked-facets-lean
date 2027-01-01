/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Edges and facets of a 3-polytope

=== HAND PROOF
A point `x` of `ℝ³` is the vector `(1, x)` of `ℝ⁴` and an affine function is a linear form on `ℝ⁴`. `Cone u`: each `u v` is exposed by a form, the `u v` span, and some form is 1 on all of them.
(1) No three vectors are dependent (`indep3`: apply the three exposing forms), and a form that is zero on three vectors of a facet and on one more vector is zero (`rank`).
(2) `two_facets`: let the form `ψ` expose the edge `ij`, and let `β ≠ 0` be zero at `i`, `j` and at one more `k`. The least `λ`, `μ` with `β + λψ ≥ 0`, `-β + μψ ≥ 0` give two facets that meet in `ij`. A facet on `ij` is a combination of the two with coefficients `≥ 0`, so it is one of them.
(3) `two_edges`: for a facet `H` at `v` let `β` be zero at `v`, at some `w` in `H` and at some `m` outside. The greatest and the least value of `β / τ` on `H` (`τ` exposes `v`) give two edges of `H` at `v`.
(4) `side`: for an edge `ij` of `H` the determinants `det (i, j, k, m)`, `k` in `H`, `m` not in `H`, all have one sign. This orients the edges of `H`.
-/

@[expose] public section

open Finset Matrix

namespace LiftLemma

variable {I : Type}

/-- The vectors of a 3-polytope in `ℝ⁴`. -/
structure Cone (u : I → Fin 4 → ℝ) : Prop where
  vert : ∀ v, ∃ τ : Fin 4 → ℝ, τ ⬝ᵥ u v = 0 ∧ ∀ k, k ≠ v → 0 < τ ⬝ᵥ u k
  span : ∀ δ : Fin 4 → ℝ, (∀ k, δ ⬝ᵥ u k = 0) → δ = 0
  one : ∃ e : Fin 4 → ℝ, ∀ k, e ⬝ᵥ u k = 1

/-- `α` exposes `H`. -/
def Exp (u : I → Fin 4 → ℝ) (α : Fin 4 → ℝ) (H : Set I) : Prop := (∀ k, 0 ≤ α ⬝ᵥ u k) ∧ ∀ k, k ∈ H ↔ α ⬝ᵥ u k = 0

/-- `H` is a facet: an exposed set with three elements, not everything. -/
def Fc (u : I → Fin 4 → ℝ) (H : Set I) : Prop := (∃ α, Exp u α H) ∧ (∃ m, m ∉ H) ∧ ∃ i j k, i ∈ H ∧ j ∈ H ∧ k ∈ H ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

/-- `ij` is an edge. -/
def Ed (u : I → Fin 4 → ℝ) (i j : I) : Prop := i ≠ j ∧ ∃ ψ, Exp u ψ {i, j}

theorem Ed.symm {u : I → Fin 4 → ℝ} {i j : I} (h : Ed u i j) : Ed u j i := ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩

theorem ker3 (a b c : Fin 4 → ℝ) : ∃ β : Fin 4 → ℝ, β ≠ 0 ∧ β ⬝ᵥ a = 0 ∧ β ⬝ᵥ b = 0 ∧ β ⬝ᵥ c = 0 := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.mulVecLin ![a, b, c]
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp)
  obtain ⟨β, hβ, n⟩ := (Submodule.ne_bot_iff _).1 h
  have q : ∀ i, (![a, b, c] : Fin 3 → Fin 4 → ℝ) i ⬝ᵥ β = 0 := fun i => congrFun (LinearMap.mem_ker.1 hβ) i
  exact ⟨β, n, by rw [dotProduct_comm]; exact q 0, by rw [dotProduct_comm]; exact q 1, by rw [dotProduct_comm]; exact q 2⟩

section

variable {u : I → Fin 4 → ℝ} (C : Cone u)

include C

theorem indep3 {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {a b c : ℝ} (h : a • u i + b • u j + c • u k = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨t1, z1, p1⟩ := C.vert i
  obtain ⟨t2, z2, p2⟩ := C.vert j
  obtain ⟨t3, z3, p3⟩ := C.vert k
  have e := fun t : Fin 4 → ℝ => congrArg (fun x => t ⬝ᵥ x) h
  have e1 := e t1; have e2 := e t2; have e3 := e t3
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero, z1, z2, z3, mul_zero, zero_add, add_zero] at e1 e2 e3
  have a1 := p1 j ij.symm; have a2 := p1 k ik.symm
  have b1 := p2 i ij; have b2 := p2 k jk.symm
  have c1 := p3 i ik; have c2 := p3 j jk
  have opp : ∀ {x y p q : ℝ}, 0 < p → 0 < q → x * p + y * q = 0 → x * y ≤ 0 ∧ (x = 0 → y = 0) ∧ (y = 0 → x = 0) := fun {x y p q} hp hq h => by
    refine ⟨?_, ?_, ?_⟩
    · have : x = - (y * q) / p := by rw [eq_div_iff hp.ne']; linarith
      rw [this]
      have : -(y * q) / p * y = -(y ^ 2 * q / p) := by ring
      rw [this]; have := div_nonneg (mul_nonneg (sq_nonneg y) hq.le) hp.le; linarith
    · rintro rfl; rw [zero_mul, zero_add] at h; exact (mul_eq_zero.1 h).resolve_right hq.ne'
    · rintro rfl; rw [zero_mul, add_zero] at h; exact (mul_eq_zero.1 h).resolve_right hp.ne'
  obtain ⟨o1, o1a, o1b⟩ := opp a1 a2 e1
  obtain ⟨o2, o2a, o2b⟩ := opp b1 b2 e2
  obtain ⟨o3, o3a, o3b⟩ := opp c1 c2 e3
  by_cases ha : a = 0
  · exact ⟨ha, o3a ha, o2a ha⟩
  have hb : b ≠ 0 := fun q => ha (o3b q)
  have hc : c ≠ 0 := fun q => ha (o2b q)
  exfalso
  rcases lt_or_gt_of_ne ha with a0 | a0 <;> rcases lt_or_gt_of_ne hb with b0 | b0 <;> rcases lt_or_gt_of_ne hc with c0 | c0 <;> nlinarith

theorem indep4 {H : Set I} {α : Fin 4 → ℝ} (hα : Exp u α H) {i j k m : I} (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H) (hm : m ∉ H) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    LinearIndependent ℝ ![u i, u j, u k, u m] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have e := congrArg (fun x => α ⬝ᵥ x) hg
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero, (hα.2 i).1 hi, (hα.2 j).1 hj, (hα.2 k).1 hk, mul_zero, zero_add] at e
  have g3 : g 3 = 0 := (mul_eq_zero.1 e).resolve_right fun q => hm ((hα.2 m).2 q)
  rw [g3, zero_smul, add_zero] at hg
  obtain ⟨g0, g1, g2⟩ := indep3 C ij ik jk hg
  intro x; fin_cases x; exacts [g0, g1, g2, g3]

theorem rank {H : Set I} {α : Fin 4 → ℝ} (hα : Exp u α H) {i j k m : I} (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H) (hm : m ∉ H) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {δ : Fin 4 → ℝ} (d1 : δ ⬝ᵥ u i = 0) (d2 : δ ⬝ᵥ u j = 0) (d3 : δ ⬝ᵥ u k = 0) (d4 : δ ⬝ᵥ u m = 0) : δ = 0 := by
  have li := indep4 C hα hi hj hk hm ij ik jk
  have det : (Matrix.of ![u i, u j, u k, u m]).det ≠ 0 := by
    have := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of ![u i, u j, u k, u m])).1 li
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  by_contra n
  refine det (Matrix.exists_mulVec_eq_zero_iff.1 ⟨δ, n, funext fun x => ?_⟩)
  show (![u i, u j, u k, u m] : Fin 4 → Fin 4 → ℝ) x ⬝ᵥ δ = 0
  rw [dotProduct_comm]; fin_cases x; exacts [d1, d2, d3, d4]

theorem mult {H : Set I} {α : Fin 4 → ℝ} (hα : Exp u α H) (hm : ∃ m, m ∉ H) {i j k : I} (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {δ : Fin 4 → ℝ} (d1 : δ ⬝ᵥ u i = 0) (d2 : δ ⬝ᵥ u j = 0) (d3 : δ ⬝ᵥ u k = 0) : ∃ c : ℝ, δ = c • α := by
  obtain ⟨m, hm⟩ := hm
  have am : α ⬝ᵥ u m ≠ 0 := fun q => hm ((hα.2 m).2 q)
  refine ⟨δ ⬝ᵥ u m / α ⬝ᵥ u m, sub_eq_zero.1 (rank C hα hi hj hk hm ij ik jk ?_ ?_ ?_ ?_)⟩ <;> rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  · rw [d1, (hα.2 i).1 hi]; ring
  · rw [d2, (hα.2 j).1 hj]; ring
  · rw [d3, (hα.2 k).1 hk]; ring
  · rw [div_mul_cancel₀ _ am, sub_self]

omit C in
/-- The least multiple of `ψ` that makes `β` nonnegative. -/
theorem wrap [Finite I] {ψ β : Fin 4 → ℝ} {Z : Set I} (hψ : Exp u ψ Z) (hZ : ∀ k ∈ Z, 0 ≤ β ⬝ᵥ u k) (ne : ∃ k, k ∉ Z) :
    ∃ c : ℝ, (∀ k, 0 ≤ (β + c • ψ) ⬝ᵥ u k) ∧ ∃ k, k ∉ Z ∧ (β + c • ψ) ⬝ᵥ u k = 0 := by
  obtain ⟨k, hk, mx⟩ := Set.exists_max_image {k | k ∉ Z} (fun k => - (β ⬝ᵥ u k) / (ψ ⬝ᵥ u k)) (Set.toFinite _) ne
  have pos : ∀ k, k ∉ Z → 0 < ψ ⬝ᵥ u k := fun k hk => lt_of_le_of_ne (hψ.1 k) fun q => hk ((hψ.2 k).2 q.symm)
  refine ⟨- (β ⬝ᵥ u k) / (ψ ⬝ᵥ u k), fun l => ?_, k, hk, ?_⟩
  · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    by_cases hl : l ∈ Z
    · rw [(hψ.2 l).1 hl]; have := hZ l hl; linarith
    · have := (div_le_iff₀ (pos l hl)).1 (mx l hl); linarith
  · rw [add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ (pos k hk).ne']; ring

theorem exists_other (a b : I) : ∃ k, k ≠ a ∧ k ≠ b := by
  by_contra n; push Not at n
  obtain ⟨β, h0, h1, h2, _⟩ := ker3 (u a) (u b) 0
  refine h0 (C.span β fun k => ?_)
  by_cases q : k = a
  · rw [q, h1]
  · rw [n k q, h2]

/-- An edge is in exactly two facets, and they meet in the edge. -/
theorem two_facets [Finite I] {i j : I} (h : Ed u i j) : ∃ H1 H2, Fc u H1 ∧ Fc u H2 ∧ i ∈ H1 ∧ j ∈ H1 ∧ i ∈ H2 ∧ j ∈ H2 ∧ (∀ k, k ∈ H1 → k ∈ H2 → k = i ∨ k = j) ∧
    ∀ H, Fc u H → i ∈ H → j ∈ H → H = H1 ∨ H = H2 := by
  obtain ⟨ij, ψ, hψ⟩ := h
  obtain ⟨k, k1, k2⟩ := exists_other C i j
  have kn : k ∉ ({i, j} : Set I) := by simp [k1, k2]
  have pk : 0 < ψ ⬝ᵥ u k := lt_of_le_of_ne (hψ.1 k) fun q => kn ((hψ.2 k).2 q.symm)
  obtain ⟨β, b0, b1, b2, b3⟩ := ker3 (u i) (u j) (u k)
  have pi : ψ ⬝ᵥ u i = 0 := (hψ.2 i).1 (by simp)
  have pj : ψ ⬝ᵥ u j = 0 := (hψ.2 j).1 (by simp)
  have mk : ∀ β : Fin 4 → ℝ, β ≠ 0 → β ⬝ᵥ u i = 0 → β ⬝ᵥ u j = 0 → β ⬝ᵥ u k = 0 →
      ∃ (c : ℝ) (k' : I), 0 ≤ c ∧ Exp u (β + c • ψ) {l | (β + c • ψ) ⬝ᵥ u l = 0} ∧ k' ∉ ({i, j} : Set I) ∧ (β + c • ψ) ⬝ᵥ u k' = 0 ∧ (β + c • ψ) ⬝ᵥ u i = 0 ∧ (β + c • ψ) ⬝ᵥ u j = 0 ∧
        Fc u {l | (β + c • ψ) ⬝ᵥ u l = 0} := fun β b0 b1 b2 b3 => by
    obtain ⟨c, h1, k', hk', z⟩ := wrap hψ (β := β) (fun l hl => by
      rcases hl with rfl | rfl
      exacts [b1.ge, b2.ge]) ⟨k, kn⟩
    have zi : (β + c • ψ) ⬝ᵥ u i = 0 := by rw [add_dotProduct, smul_dotProduct, b1, pi]; simp
    have zj : (β + c • ψ) ⬝ᵥ u j = 0 := by rw [add_dotProduct, smul_dotProduct, b2, pj]; simp
    have c0 : 0 ≤ c := by
      have := h1 k
      rw [add_dotProduct, smul_dotProduct, b3, zero_add, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_left this pk
    refine ⟨c, k', c0, ⟨h1, fun l => Iff.rfl⟩, hk', z, zi, zj, ⟨_, h1, fun l => Iff.rfl⟩, ?_, i, j, k', zi, zj, z, ij, fun q => hk' (by simp [q]), fun q => hk' (by simp [q])⟩
    by_contra n; push Not at n
    have e := C.span _ n
    have : c * ψ ⬝ᵥ u k = 0 := by
      have := n k
      change (β + c • ψ) ⬝ᵥ u k = 0 at this
      rwa [add_dotProduct, smul_dotProduct, b3, zero_add, smul_eq_mul] at this
    have c0 := (mul_eq_zero.1 this).resolve_right pk.ne'
    rw [c0, zero_smul, add_zero] at e
    exact b0 e
  obtain ⟨c1, k1', c10, e1, kn1, z1, i1, j1, f1⟩ := mk β b0 b1 b2 b3
  obtain ⟨c2, k2', c20, e2, kn2, z2, i2, j2, f2⟩ := mk (-β) (neg_ne_zero.2 b0) (by rw [neg_dotProduct, b1, neg_zero]) (by rw [neg_dotProduct, b2, neg_zero]) (by rw [neg_dotProduct, b3, neg_zero])
  have sumv : ∀ l, (β + c1 • ψ) ⬝ᵥ u l + (-β + c2 • ψ) ⬝ᵥ u l = (c1 + c2) * ψ ⬝ᵥ u l := fun l => by
    simp only [add_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul]; ring
  have cp : 0 < c1 + c2 := by
    refine lt_of_le_of_ne (add_nonneg c10 c20) fun q => ?_
    obtain ⟨m, hm⟩ := f1.2.1
    have s := sumv m
    rw [← q, zero_mul] at s
    have a := e1.1 m; have b := e2.1 m
    exact hm (show (β + c1 • ψ) ⬝ᵥ u m = 0 by linarith)
  have meet : ∀ l, (β + c1 • ψ) ⬝ᵥ u l = 0 → (-β + c2 • ψ) ⬝ᵥ u l = 0 → l = i ∨ l = j := fun l h1 h2 => by
    have s := sumv l
    rw [h1, h2, add_zero] at s
    have := (mul_eq_zero.1 s.symm).resolve_left cp.ne'
    simpa using (hψ.2 l).2 this
  refine ⟨_, _, f1, f2, i1, j1, i2, j2, meet, fun H hH hi hj => ?_⟩
  obtain ⟨⟨α, hα⟩, _, a, b, c, ha, hb, hc, ab, ac, bc⟩ := hH
  have n12 : (-β + c2 • ψ) ⬝ᵥ u k1' ≠ 0 := fun q => kn1 (by simpa using meet _ z1 q)
  have n21 : (β + c1 • ψ) ⬝ᵥ u k2' ≠ 0 := fun q => kn2 (by simpa using meet _ q z2)
  have hk1 : i ≠ k1' ∧ j ≠ k1' := ⟨fun q => kn1 (by simp [q]), fun q => kn1 (by simp [q])⟩
  have comb : α = (α ⬝ᵥ u k2' / (β + c1 • ψ) ⬝ᵥ u k2') • (β + c1 • ψ) + (α ⬝ᵥ u k1' / (-β + c2 • ψ) ⬝ᵥ u k1') • (-β + c2 • ψ) := by
    refine sub_eq_zero.1 (rank C e1 (i := i) (j := j) (k := k1') (m := k2') i1 j1 z1 n21 ij hk1.1 hk1.2 ?_ ?_ ?_ ?_) <;> rw [sub_dotProduct, add_dotProduct, smul_dotProduct (_ / _), smul_dotProduct (_ / _), smul_eq_mul, smul_eq_mul]
    · rw [(hα.2 i).1 hi, i1, i2]; ring
    · rw [(hα.2 j).1 hj, j1, j2]; ring
    · rw [z1, div_mul_cancel₀ _ n12]; ring
    · rw [z2, div_mul_cancel₀ _ n21]; ring
  set x := α ⬝ᵥ u k2' / (β + c1 • ψ) ⬝ᵥ u k2'
  set y := α ⬝ᵥ u k1' / (-β + c2 • ψ) ⬝ᵥ u k1'
  have x0 : 0 ≤ x := div_nonneg (hα.1 _) (e1.1 _)
  have y0 : 0 ≤ y := div_nonneg (hα.1 _) (e2.1 _)
  have val : ∀ l, α ⬝ᵥ u l = x * (β + c1 • ψ) ⬝ᵥ u l + y * (-β + c2 • ψ) ⬝ᵥ u l := fun l => by
    conv_lhs => rw [comb]
    rw [add_dotProduct, smul_dotProduct x, smul_dotProduct y, smul_eq_mul, smul_eq_mul]
  have hex : ∃ l ∈ H, l ≠ i ∧ l ≠ j := by
    by_contra n; push Not at n
    have na := n a ha; have nb := n b hb; have nc := n c hc
    by_cases q : a = i
    · subst q; exact bc ((nb ab.symm).trans (nc ac.symm).symm)
    · by_cases q' : b = i
      · subst q'; exact ac ((na q).trans (nc bc.symm).symm)
      · exact ab ((na q).trans (nb q').symm)
  rcases x0.eq_or_lt with hx | hx
  · right
    have yn : y ≠ 0 := fun q => by
      obtain ⟨m, hm⟩ := ‹∃ m, m ∉ H›
      exact hm ((hα.2 m).2 (by rw [val m, ← hx, q]; ring))
    refine Set.ext fun l => ?_
    rw [hα.2 l, val l, ← hx, zero_mul, zero_add, mul_eq_zero, or_iff_right yn]; rfl
  rcases y0.eq_or_lt with hy | hy
  · left
    refine Set.ext fun l => ?_
    rw [hα.2 l, val l, ← hy, zero_mul, add_zero, mul_eq_zero, or_iff_right hx.ne']; rfl
  · obtain ⟨l, hl, l1, l2⟩ := hex
    have v := val l
    rw [(hα.2 l).1 hl] at v
    have p := mul_nonneg hx.le (e1.1 l); have q := mul_nonneg hy.le (e2.1 l)
    have z := (mul_eq_zero.1 (by linarith : x * (β + c1 • ψ) ⬝ᵥ u l = 0)).resolve_left hx.ne'
    have z' := (mul_eq_zero.1 (by linarith : y * (-β + c2 • ψ) ⬝ᵥ u l = 0)).resolve_left hy.ne'
    rcases meet l z z' with q | q
    exacts [absurd q l1, absurd q l2]

/-- A form that is positive on `H` outside `v, j` and zero at `v, j` can be made to expose `vj`. -/
theorem edge_in [Finite I] {H : Set I} {α ρ : Fin 4 → ℝ} (hα : Exp u α H) {v j : I} (hv : v ∈ H) (hj : j ∈ H) (vj : v ≠ j) (r1 : ρ ⬝ᵥ u v = 0) (r2 : ρ ⬝ᵥ u j = 0)
    (r3 : ∀ k ∈ H, k ≠ v → k ≠ j → 0 < ρ ⬝ᵥ u k) : Ed u v j := by
  obtain ⟨M, hM⟩ := (Set.toFinite (Set.range fun k => - (ρ ⬝ᵥ u k) / (α ⬝ᵥ u k))).bddAbove
  have val : ∀ k, (ρ + (M + 1) • α) ⬝ᵥ u k = ρ ⬝ᵥ u k + (M + 1) * α ⬝ᵥ u k := fun k => by rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have off : ∀ k, k ∉ H → 0 < (ρ + (M + 1) • α) ⬝ᵥ u k := fun k hk => by
    have p : 0 < α ⬝ᵥ u k := lt_of_le_of_ne (hα.1 k) fun q => hk ((hα.2 k).2 q.symm)
    have := (div_le_iff₀ p).1 (hM ⟨k, rfl⟩)
    rw [val]; nlinarith
  have on : ∀ k, k ∈ H → (ρ + (M + 1) • α) ⬝ᵥ u k = ρ ⬝ᵥ u k := fun k hk => by rw [val, (hα.2 k).1 hk]; ring
  have cases' : ∀ k, (k = v ∨ k = j) ∨ 0 < (ρ + (M + 1) • α) ⬝ᵥ u k := fun k => by
    by_cases h1 : k = v
    · exact Or.inl (Or.inl h1)
    by_cases h2 : k = j
    · exact Or.inl (Or.inr h2)
    by_cases hk : k ∈ H
    · rw [on k hk]; exact Or.inr (r3 k hk h1 h2)
    · exact Or.inr (off k hk)
  have zv : ∀ k, (k = v ∨ k = j) → (ρ + (M + 1) • α) ⬝ᵥ u k = 0 := fun k hk => by
    rcases hk with rfl | rfl
    exacts [by rw [on _ hv, r1], by rw [on _ hj, r2]]
  refine ⟨vj, ρ + (M + 1) • α, fun k => ?_, fun k => ?_⟩
  · rcases cases' k with h | h
    exacts [(zv k h).ge, h.le]
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨zv k, fun q => ?_⟩
    rcases cases' k with h | h
    exacts [h, absurd q h.ne']

/-- A facet has two edges at each of its vertices. -/
theorem two_edges [Finite I] {H : Set I} (hH : Fc u H) {v : I} (hv : v ∈ H) : ∃ j j', j ∈ H ∧ j' ∈ H ∧ j ≠ j' ∧ Ed u v j ∧ Ed u v j' := by
  obtain ⟨⟨α, hα⟩, ⟨m, hm⟩, a, b, c, ha, hb, hc, ab, ac, bc⟩ := hH
  obtain ⟨w, w', hw, hw', w1, w2, ww⟩ : ∃ w w', w ∈ H ∧ w' ∈ H ∧ w ≠ v ∧ w' ≠ v ∧ w ≠ w' := by
    by_cases q : a = v
    · exact ⟨b, c, hb, hc, fun e => ab (q.trans e.symm), fun e => ac (q.trans e.symm), bc⟩
    · by_cases q' : b = v
      · exact ⟨a, c, ha, hc, q, fun e => bc (q'.trans e.symm), ac⟩
      · exact ⟨a, b, ha, hb, q, q', ab⟩
  obtain ⟨τ, t0, tp⟩ := C.vert v
  obtain ⟨β, b0, b1, b2, b3⟩ := ker3 (u v) (u w) (u m)
  have bw : ∀ k ∈ H, k ≠ v → k ≠ w → β ⬝ᵥ u k ≠ 0 := fun k hk k1 k2 q => b0 (rank C hα hv hw hk hm w1.symm k1.symm k2.symm b1 b2 q b3)
  have ext : ∀ β : Fin 4 → ℝ, β ⬝ᵥ u v = 0 → β ⬝ᵥ u w = 0 → (∀ k ∈ H, k ≠ v → k ≠ w → β ⬝ᵥ u k ≠ 0) →
      ∃ j ∈ H, j ≠ v ∧ Ed u v j ∧ ∀ k ∈ H, k ≠ v → β ⬝ᵥ u k / τ ⬝ᵥ u k ≤ β ⬝ᵥ u j / τ ⬝ᵥ u j := fun β b1 b2 bw => by
    obtain ⟨j, ⟨hj, jv⟩, mx⟩ := Set.exists_max_image {k | k ∈ H ∧ k ≠ v} (fun k => β ⬝ᵥ u k / τ ⬝ᵥ u k) (Set.toFinite _) ⟨w, hw, w1⟩
    refine ⟨j, hj, jv, ?_, fun k hk k1 => mx k ⟨hk, k1⟩⟩
    have val : ∀ k, ((β ⬝ᵥ u j / τ ⬝ᵥ u j) • τ - β) ⬝ᵥ u k = (β ⬝ᵥ u j / τ ⬝ᵥ u j) * τ ⬝ᵥ u k - β ⬝ᵥ u k := fun k => by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have rv : ((β ⬝ᵥ u j / τ ⬝ᵥ u j) • τ - β) ⬝ᵥ u v = 0 := by rw [val, t0, b1]; ring
    have rj : ((β ⬝ᵥ u j / τ ⬝ᵥ u j) • τ - β) ⬝ᵥ u j = 0 := by rw [val, div_mul_cancel₀ _ (tp j jv).ne', sub_self]
    refine edge_in C hα hv hj jv.symm rv rj fun k hk k1 k2 => lt_of_le_of_ne ?_ fun q => ?_
    · rw [val]; have := (div_le_iff₀ (tp k k1)).1 (mx k ⟨hk, k1⟩); linarith
    · obtain ⟨c, hc⟩ := mult C hα ⟨m, hm⟩ hv hj hk jv.symm k1.symm k2.symm rv rj q.symm
      have v1 := val w; have v2 := val w'
      rw [hc, smul_dotProduct, (hα.2 _).1 hw, b2, smul_zero, sub_zero] at v1
      have z := (mul_eq_zero.1 v1.symm).resolve_right (tp w w1).ne'
      rw [hc, smul_dotProduct, (hα.2 _).1 hw', z, smul_zero, zero_mul, zero_sub] at v2
      exact bw w' hw' w2 ww.symm (by linarith)
  obtain ⟨j, hj, jv, ej, mj⟩ := ext β b1 b2 bw
  obtain ⟨j', hj', jv', ej', mj'⟩ := ext (-β) (by rw [neg_dotProduct, b1, neg_zero]) (by rw [neg_dotProduct, b2, neg_zero]) fun k hk k1 k2 => by rw [neg_dotProduct]; exact neg_ne_zero.2 (bw k hk k1 k2)
  refine ⟨j, j', hj, hj', ?_, ej, ej'⟩
  rintro rfl
  have a1 := mj w hw w1; have a2 := mj' w hw w1; have a3 := mj w' hw' w2; have a4 := mj' w' hw' w2
  simp only [neg_dotProduct, neg_div, b2, zero_div, neg_zero] at a1 a2 a3 a4
  have : β ⬝ᵥ u w' / τ ⬝ᵥ u w' = 0 := by linarith
  rcases div_eq_zero_iff.1 this with q | q
  exacts [bw w' hw' w2 ww.symm q, (tp w' w2).ne' q]

/-! ## Orientation -/

omit C in
/-- The determinant of four vectors. -/
noncomputable def dt (u : I → Fin 4 → ℝ) (i j k m : I) : ℝ := (Matrix.of ![u i, u j, u k, u m]).det

omit C in
theorem dt_form (a b c : Fin 4 → ℝ) : (∃ γ : Fin 4 → ℝ, ∀ x, (Matrix.of ![a, b, c, x]).det = γ ⬝ᵥ x) ∧ ∃ γ : Fin 4 → ℝ, ∀ x, (Matrix.of ![a, b, x, c]).det = γ ⬝ᵥ x := by
  constructor
  · refine ⟨fun n => (Matrix.of ![a, b, c, Pi.single n 1]).det, fun x => ?_⟩
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct, Fin.succAbove, Pi.single_apply, Matrix.submatrix]
    ring
  · refine ⟨fun n => (Matrix.of ![a, b, Pi.single n 1, c]).det, fun x => ?_⟩
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct, Fin.succAbove, Pi.single_apply, Matrix.submatrix]
    ring

omit C in
theorem dt_swap (i j k m : I) : dt u j i k m = - dt u i j k m ∧ dt u i k j m = - dt u i j k m ∧ dt u i j m k = - dt u i j k m := by
  unfold dt
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
    ring

/-- `H` is on the left of `i → j`. -/
def Or (u : I → Fin 4 → ℝ) (H : Set I) (i j : I) : Prop := i ∈ H ∧ j ∈ H ∧ ∀ k ∈ H, k ≠ i → k ≠ j → ∀ m, m ∉ H → 0 < dt u i j k m

theorem side {H : Set I} (hH : Fc u H) {i j : I} (e : Ed u i j) (hi : i ∈ H) (hj : j ∈ H) : Or u H i j ∨ Or u H j i := by
  obtain ⟨⟨α, hα⟩, ⟨m0, hm0⟩, a, b, c, ha, hb, hc, ab, ac, bc⟩ := hH
  obtain ⟨ij, ψ, hψ⟩ := e
  obtain ⟨k0, hk0, n1, n2⟩ : ∃ l ∈ H, l ≠ i ∧ l ≠ j := by
    by_contra n; push Not at n
    have na := n a ha; have nb := n b hb; have nc := n c hc
    by_cases q : a = i
    · subst q; exact bc ((nb ab.symm).trans (nc ac.symm).symm)
    · by_cases q' : b = i
      · subst q'; exact ac ((na q).trans (nc bc.symm).symm)
      · exact ab ((na q).trans (nb q').symm)
  have pp : ∀ k, k ≠ i → k ≠ j → 0 < ψ ⬝ᵥ u k := fun k k1 k2 => lt_of_le_of_ne (hψ.1 k) fun q => by
    have := (hψ.2 k).2 q.symm; simp [k1, k2] at this
  have ap : ∀ m, m ∉ H → 0 < α ⬝ᵥ u m := fun m hm => lt_of_le_of_ne (hα.1 m) fun q => hm ((hα.2 m).2 q.symm)
  have nz : ∀ k ∈ H, k ≠ i → k ≠ j → ∀ m, m ∉ H → dt u i j k m ≠ 0 := fun k hk k1 k2 m hm => by
    have li := indep4 C hα hi hj hk hm ij k1.symm k2.symm
    have := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of ![u i, u j, u k, u m])).1 li
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  have same : ∀ i' j' : I, dt u i' j' i' m0 = 0 ∧ dt u i' j' j' m0 = 0 ∧ ∀ k, dt u i' j' k i' = 0 ∧ dt u i' j' k j' = 0 ∧ dt u i' j' k k = 0 := fun i' j' => by
    unfold dt
    refine ⟨Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl, Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl, fun k => ⟨Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl, Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl, Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl⟩⟩
  -- the sign does not depend on `k`, nor on `m`
  have key : ∀ k ∈ H, k ≠ i → k ≠ j → ∀ m, m ∉ H → ∃ r : ℝ, 0 < r ∧ dt u i j k m = r * dt u i j k0 m0 := fun k hk k1 k2 m hm => by
    obtain ⟨γ, hγ⟩ := (dt_form (u i) (u j) (u m0)).2
    have hγ : ∀ k, dt u i j k m0 = γ ⬝ᵥ u k := fun k => hγ (u k)
    obtain ⟨c, hc⟩ := mult C hα ⟨m0, hm0⟩ (δ := γ - (dt u i j k0 m0 / ψ ⬝ᵥ u k0) • ψ) hi hj hk0 ij n1.symm n2.symm
      (by rw [sub_dotProduct, smul_dotProduct, ← hγ, (same i j).1, (hψ.2 i).1 (by simp)]; simp)
      (by rw [sub_dotProduct, smul_dotProduct, ← hγ, (same i j).2.1, (hψ.2 j).1 (by simp)]; simp)
      (by rw [sub_dotProduct, smul_dotProduct, ← hγ, smul_eq_mul, div_mul_cancel₀ _ (pp k0 n1 n2).ne', sub_self])
    have e1 : dt u i j k m0 = dt u i j k0 m0 / ψ ⬝ᵥ u k0 * ψ ⬝ᵥ u k := by
      have := congrArg (fun x => x ⬝ᵥ u k) hc
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, (hα.2 k).1 hk, mul_zero, ← hγ] at this
      linarith
    obtain ⟨γ', hγ'⟩ := (dt_form (u i) (u j) (u k)).1
    have hγ' : ∀ m, dt u i j k m = γ' ⬝ᵥ u m := fun m => hγ' (u m)
    obtain ⟨c', hc'⟩ := mult C hα ⟨m0, hm0⟩ (δ := γ') hi hj hk ij k1.symm k2.symm (by rw [← hγ', ((same i j).2.2 k).1]) (by rw [← hγ', ((same i j).2.2 k).2.1]) (by rw [← hγ', ((same i j).2.2 k).2.2])
    have e2 : ∀ m, dt u i j k m = c' * α ⬝ᵥ u m := fun m => by rw [hγ', hc', smul_dotProduct, smul_eq_mul]
    refine ⟨ψ ⬝ᵥ u k / ψ ⬝ᵥ u k0 * (α ⬝ᵥ u m / α ⬝ᵥ u m0), mul_pos (div_pos (pp k k1 k2) (pp k0 n1 n2)) (div_pos (ap m hm) (ap m0 hm0)), ?_⟩
    have e3 := e2 m0
    have p0 := (ap m0 hm0).ne'
    have : c' = dt u i j k m0 / α ⬝ᵥ u m0 := by rw [eq_div_iff p0]; exact e3.symm
    rw [e2 m, this, e1]; ring
  rcases lt_or_gt_of_ne (nz k0 hk0 n1 n2 m0 hm0) with s | s
  · right
    refine ⟨hj, hi, fun k hk k1 k2 m hm => ?_⟩
    obtain ⟨r, r0, hr⟩ := key k hk k2 k1 m hm
    rw [(dt_swap i j k m).1, hr]
    have := mul_neg_of_pos_of_neg r0 s; linarith
  · left
    refine ⟨hi, hj, fun k hk k1 k2 m hm => ?_⟩
    obtain ⟨r, r0, hr⟩ := key k hk k1 k2 m hm
    rw [hr]; exact mul_pos r0 s

end

end LiftLemma
