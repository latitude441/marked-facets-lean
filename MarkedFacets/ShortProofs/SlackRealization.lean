/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.SlackFlag

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. P is a polytope of dimension d, T a spanning forest of its graph of non-incident pairs (vertex, facet), and S the set of the normalized
matrices of Step 3.b. For m ∈ S the rows x_a = (m(a, g_0), …, m(a, g_d)) are, up to positive factors, the vertex vectors of a realization of P with
the normalized matrix m.

By Step 3.b the x_a span R^(d+1), and there are linear forms H_g with H_g(x_a) = m(a, g) for all vertices a and facets g. So H_g(x_a) is 0 for a ∈ g
and positive otherwise. The sum Λ of all H_g is positive at each x_a. So the cone K over the x_a is pointed.

Prescribed faces. For a face τ of P the sum of the H_g with g ⊇ τ is 0 at x_a exactly for a ∈ τ, because a face of P is the intersection of the facets
that contain it. So it exposes a face K_τ of K that contains exactly the x_a with a ∈ τ (`prescribed`). A complete flag of faces of P gives a strict
chain of d + 2 faces of K, and this forces dim K_τ = dim τ + 1. In particular the x_a give all extreme rays of K, each once.

There are no other faces (`no_more`, `in_prescribed`). This goes by induction on dim τ, for all faces of K_τ; it is clear for points and segments. Let
A be a facet of K_τ that is prescribed, A = K_σ, and let R be a ridge of K_τ in A. By induction R = K_ρ for a ridge ρ of τ. The face τ has exactly two
facets that contain ρ. Both give facets of K_τ through R, and a ridge is in two facets only. So the neighbour of A across R is prescribed also. The
facets of a cone are connected across ridges, so all facets of K_τ are prescribed, and by induction so are their faces.

Conclusion (`slice`). The slice Λ = 1 of K is a polytope with the vertices x_a / Λ(x_a) and with the faces of P. So it is a realization w of P. The
facet forms are unique up to positive factors, so the slack matrix of w has the entries m(a, g)/Λ(x_a) up to a positive factor for each column. The
matrix m arises from it by positive factors of the rows and the columns, and the normalization on the forest T gives back m.

=== STATEMENTS
* slack2 : for a polytope with vertex list v in R^(n+1), a spanning forest T, a complete flag t with vertices a_i and facets g_i along it, and m ∈ `NF
  v T` (the set S of the paper): there are a realization w, a linear bijection B from R × R^(n+1) to R^(n+2) and numbers c_i > 0 with B(1, w_i) = c_i
  (m(i, g_0), …, m(i, g_(n+1))); the matrix m comes from the slack matrix of w by positive factors of rows and columns; and m is the only element of S
  that does. This is the statement of the paper with d = n + 1, so for each d ≥ 1. "With the normalized matrix m" is written as the last two parts. No
  hypothesis is added. Used from the library: Step 3.a (facet forms are unique up to factors) and Step 3.b, the rank count along flags, the diamond
  property of the face lattice and the uniqueness of the normalization on a spanning forest.
-/

open Module MvPolynomial
open PL.M5
open PT4.GConv
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4.G (Reg coord)
open PT4Fin (Eh hom)

namespace MarkedFacetsShort.SlackRealization

section ridges

variable {V F E₀ E : Type} [Finite V] [Fintype F] [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {p : V → E₀} {Zf : F → Set V} {x : V → E} {φ : F → Dual ℝ E}

/-- slack exposure: the sum of the forms `H_g`, `g ⊇ τ`, exposes a face of the cone that contains `x_a` exactly for `a ∈ τ` -/
theorem prescribed (h : Pat p Zf x φ) {Z : Set V} (hZ : Vf p Z) : Vf x Z := by
  classical
  have pn : ∀ z i, 0 ≤ φ z (x i) := fun z i => by by_cases hi : i ∈ Zf z; exacts [(h.zero z i hi).ge, (h.pos z i hi).le]
  refine ⟨∑ z ∈ Finset.univ.filter (fun z => Z ⊆ Zf z), φ z, fun i hi => ?_, fun i hi => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun z hz => h.zero z i ((Finset.mem_filter.1 hz).2 hi)
  · rw [LinearMap.sum_apply]
    obtain ⟨z, hz, hiz⟩ := h.sep Z hZ i hi
    exact Finset.sum_pos' (fun z _ => pn z i) ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, h.pos z i hiz⟩

omit [Finite V] in
/-- a vector of the span of B on which the form of the hyperplane A vanishes is in the span of A -/
theorem mem_hyper {A B : Set V} (hAB : A ⊆ B) (hr : rk x B = rk x A + 1) {ψ : Dual ℝ E} (ψ0 : ∀ i ∈ A, ψ (x i) = 0) {k : V} (hk : k ∈ B) (ψ1 : ψ (x k) ≠ 0)
    {y : E} (hy : y ∈ Submodule.span ℝ (x '' B)) : ∃ a : ℝ, ∃ u ∈ Submodule.span ℝ (x '' A), y = a • x k + u := by
  let W := Submodule.span ℝ {x k} ⊔ Submodule.span ℝ (x '' A)
  have w1 : W ≤ Submodule.span ℝ (x '' B) := sup_le (Submodule.span_le.2 (by rintro _ rfl; exact Submodule.subset_span ⟨k, hk, rfl⟩)) (Submodule.span_mono (Set.image_mono hAB))
  have w2 : Submodule.span ℝ (x '' A) < W := by
    refine lt_of_le_of_ne le_sup_right fun q => ψ1 (zero_span ψ0 _ ?_)
    rw [q]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have w3 := Submodule.finrank_lt_finrank_of_lt w2
  unfold rk at hr
  have w4 : W = Submodule.span ℝ (x '' B) := Submodule.eq_of_le_of_finrank_le w1 (by omega)
  rw [← w4] at hy
  obtain ⟨y, hy, u, hu, e⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨a, u, hu, e.symm⟩

/-- FACETS ARE CONNECTED ACROSS RIDGES, with the induction: if in every prescribed facet A of τ all faces of the cone are prescribed, then each face G ≠ τ of the cone in τ lies in a prescribed facet.
Take a prescribed facet A for which the value of its form at a relatively interior point z of G, divided by the value at an interior point c of τ, is the least, λ. If λ > 0 the point z' = z - λc is on A and all
prescribed facets have a value ≥ 0 at it, but the form h of G is negative. So a ridge of A in a form that is negative at z' exists; the second facet of τ through this ridge is prescribed, a contradiction. -/
theorem in_prescribed (h : Pat p Zf x φ) {τ : Set V} (hτ : Vf p τ) (ih : ∀ A, Vf p A → A ⊂ τ → ∀ G, Vf x G → G ⊆ A → Vf p G) {G : Set V} (hG : Vf x G) (hGτ : G ⊂ τ) :
    ∃ A, Vf p A ∧ A ⊂ τ ∧ G ⊆ A := by
  classical
  have := Fintype.ofFinite V
  -- a prescribed facet exists
  obtain ⟨f, f0, f1⟩ := hG
  have ne : τ ≠ ∅ := fun q => by rw [q] at hGτ; exact hGτ.2 (Set.empty_subset _)
  obtain ⟨A0, ⟨a1, a2⟩, amax⟩ := Set.exists_max_image {A | Vf p A ∧ A ⊂ τ} Set.ncard (Set.toFinite _) ⟨∅, h.empty, lt_of_le_of_ne (Set.empty_subset _) ne.symm⟩
  have ar : rk p τ = rk p A0 + 1 := by
    have l := face_rk_lt a1 a2
    by_contra q
    obtain ⟨H, h1, h2, h3⟩ := between a1 hτ a2 (by omega)
    exact absurd (amax H ⟨h1, h3⟩) (not_le.2 (Set.ncard_lt_ncard h2 (Set.toFinite _)))
  choose! a ha0 ha1 using fun A (hA : Vf p A) => prescribed h hA
  have an : ∀ A, Vf p A → ∀ i, 0 ≤ a A (x i) := fun A hA i => by by_cases hi : i ∈ A; exacts [(ha0 A hA i hi).ge, (ha1 A hA i hi).le]
  let z : E := ∑ i ∈ G.toFinset, x i
  let c : E := ∑ i ∈ τ.toFinset, x i
  have val : ∀ (S : Set V) (g : Dual ℝ E), g (∑ i ∈ S.toFinset, x i) = ∑ i ∈ S.toFinset, g (x i) := fun S g => map_sum _ _ _
  have cp : ∀ (B : Set V) (g : Dual ℝ E), (∀ i ∈ B, g (x i) = 0) → (∀ i, i ∉ B → 0 < g (x i)) → B ⊂ τ → 0 < g c := fun B g g0 g1 hB => by
    obtain ⟨j, hj, hjB⟩ := Set.exists_of_ssubset hB
    show 0 < g (∑ i ∈ τ.toFinset, x i)
    rw [val]
    exact Finset.sum_pos' (fun i _ => by by_cases hi : i ∈ B; exacts [(g0 i hi).ge, (g1 i hi).le]) ⟨j, Set.mem_toFinset.2 hj, g1 j hjB⟩
  have mz : z ∈ Submodule.span ℝ (x '' τ) := Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i, hGτ.1 (Set.mem_toFinset.1 hi), rfl⟩
  have mc : c ∈ Submodule.span ℝ (x '' τ) := Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i, Set.mem_toFinset.1 hi, rfl⟩
  obtain ⟨A, ⟨hA, hAτ, hAr⟩, hmin⟩ := Set.exists_min_image {A | Vf p A ∧ A ⊂ τ ∧ rk p τ = rk p A + 1} (fun A => a A z / a A c) (Set.toFinite _) ⟨A0, a1, a2, ar⟩
  have Ac := cp A (a A) (ha0 A hA) (ha1 A hA) hAτ
  have zn : 0 ≤ a A z := by
    show 0 ≤ a A (∑ i ∈ G.toFinset, x i)
    rw [val]; exact Finset.sum_nonneg fun i _ => an A hA i
  set l := a A z / a A c with hl
  have l0 : 0 ≤ l := div_nonneg zn Ac.le
  rcases l0.eq_or_lt with q | q
  · -- the value is 0: G is in A
    refine ⟨A, hA, hAτ, fun i hi => ?_⟩
    have e : a A (∑ i ∈ G.toFinset, x i) = 0 := (div_eq_zero_iff.1 q.symm).resolve_right Ac.ne'
    rw [val, Finset.sum_eq_zero_iff_of_nonneg fun i _ => an A hA i] at e
    by_contra hiA
    exact (ha1 A hA i hiA).ne' (e i (Set.mem_toFinset.2 hi))
  exfalso
  let z' : E := z - l • c
  have mz' : z' ∈ Submodule.span ℝ (x '' τ) := Submodule.sub_mem _ mz (Submodule.smul_mem _ _ mc)
  have zv : ∀ g : Dual ℝ E, g z' = g z - l * g c := fun g => by show g (z - l • c) = _; rw [map_sub, map_smul, smul_eq_mul]
  have zA : a A z' = 0 := by rw [zv, hl, div_mul_cancel₀ _ Ac.ne', sub_self]
  have zB : ∀ B, Vf p B → B ⊂ τ → rk p τ = rk p B + 1 → 0 ≤ a B z' := fun B h1 h2 h3 => by
    have := hmin B ⟨h1, h2, h3⟩
    rw [le_div_iff₀ (cp B (a B) (ha0 B h1) (ha1 B h1) h2)] at this
    rw [zv]; linarith
  have zf : f z' < 0 := by
    have e : f z = 0 := by
      show f (∑ i ∈ G.toFinset, x i) = 0
      rw [val]; exact Finset.sum_eq_zero fun i hi => f0 i (Set.mem_toFinset.1 hi)
    rw [zv, e]
    have := mul_pos q (cp G f f0 f1 hGτ)
    linarith
  have mA : z' ∈ Submodule.span ℝ (x '' A) := by
    obtain ⟨j, hj, hjA⟩ := Set.exists_of_ssubset hAτ
    obtain ⟨b, u, hu, e⟩ := mem_hyper (x := x) hAτ.1 (by rw [h.rank_eq hτ, h.rank_eq hA, hAr]) (ha0 A hA) hj (ha1 A hA j hjA).ne' mz'
    have b0 : b = 0 := by
      have := zA
      rw [e, map_add, map_smul, zero_span (ha0 A hA) u hu, add_zero, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (ha1 A hA j hjA).ne'
    rw [e, b0, zero_smul, zero_add]; exact hu
  -- a form that is ≥ 0 on A and negative at z', with the largest zero set on A
  obtain ⟨Z, ⟨g, g0, g1, rfl⟩, zmax⟩ := Set.exists_max_image {Z | ∃ g : Dual ℝ E, (∀ i ∈ A, 0 ≤ g (x i)) ∧ g z' < 0 ∧ Z = {i | i ∈ A ∧ g (x i) = 0}} Set.ncard (Set.toFinite _)
    ⟨_, f, fun i _ => by by_cases hi : i ∈ G; exacts [(f0 i hi).ge, (f1 i hi).le], zf, rfl⟩
  set Z := {i | i ∈ A ∧ g (x i) = 0} with hZdef
  have Zx : Vf x Z := rel_face (prescribed h hA) g g0
  have Zp : Vf p Z := ih A hA hAτ Z Zx fun i hi => hi.1
  have ZA : Z ⊂ A := lt_of_le_of_ne (fun i hi => hi.1) fun e => g1.ne (zero_span (Z := A) (fun i hi => by rw [← e] at hi; exact hi.2) _ mA)
  have r1 := face_rk_lt Zp ZA
  obtain ⟨j, hj, hjZ⟩ := Set.exists_of_ssubset ZA
  have gj : 0 < g (x j) := lt_of_le_of_ne (g0 j hj) fun e => hjZ ⟨hj, e.symm⟩
  by_cases hr : rk p A = rk p Z + 1
  · -- Z is a ridge: the second facet through it is prescribed
    obtain ⟨B, hB, b1, b2, b3, b4⟩ := diamond Zp hA hτ ZA.1 hAτ
    have hjB : j ∉ B := fun q' => hjZ (b3 j q' hj)
    have Bτ : B ⊂ τ := lt_of_le_of_ne b2 fun e => hjB (e ▸ hAτ.1 hj)
    obtain ⟨b, u, hu, e⟩ := mem_hyper (x := x) ZA.1 (by rw [h.rank_eq hA, h.rank_eq Zp, hr]) (fun i hi => hi.2) hj gj.ne' mA
    have v1 := zB B hB Bτ (by omega)
    have v2 := g1
    rw [e, map_add, map_smul, zero_span (fun i hi => ha0 B hB i (b1.1 hi)) u hu, add_zero, smul_eq_mul] at v1
    rw [e, map_add, map_smul, zero_span (Z := Z) (fun i hi => hi.2) u hu, add_zero, smul_eq_mul] at v2
    have b0 : 0 ≤ b := nonneg_of_mul_nonneg_left v1 (ha1 B hB j hjB)
    exact absurd (mul_nonneg b0 gj.le) (not_le.2 v2)
  · -- otherwise tilt the form around Z and z'
    let W := Submodule.span ℝ (x '' Z) ⊔ Submodule.span ℝ {z'}
    have hW : finrank ℝ W ≤ rk x Z + 1 := by
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
      exact (finrank_span_le_card ({z'} : Set E)).trans (by simp)
    obtain ⟨k, hk, hkW⟩ : ∃ k ∈ A, x k ∉ W := by
      by_contra hc
      push Not at hc
      have : Submodule.span ℝ (x '' A) ≤ W := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hc i hi)
      have := Submodule.finrank_mono this
      have e1 := h.rank_eq hA
      have e2 := h.rank_eq Zp
      unfold rk at hr r1 hW e1 e2
      omega
    obtain ⟨t0, t1, t2⟩ := Submodule.exists_le_ker_of_notMem hkW
    obtain ⟨t, tk, tZ, tz⟩ : ∃ t : Dual ℝ E, 0 < t (x k) ∧ (∀ i ∈ Z, t (x i) = 0) ∧ t z' = 0 := by
      have a1 : ∀ i ∈ Z, t0 (x i) = 0 := fun i hi => t2 (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩))
      have a2 : t0 z' = 0 := t2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      rcases lt_or_gt_of_ne t1 with q | q
      · exact ⟨-t0, by simpa using q, fun i hi => by simp [a1 i hi], by simp [a2]⟩
      · exact ⟨t0, q, a1, a2⟩
    obtain ⟨i0, ⟨hi0, hi1⟩, imin⟩ := Set.exists_min_image {i | i ∈ A ∧ 0 < t (x i)} (fun i => g (x i) / t (x i)) (Set.toFinite _) ⟨k, hk, tk⟩
    set s := g (x i0) / t (x i0) with hs
    have s0 : 0 ≤ s := div_nonneg (g0 i0 hi0) hi1.le
    let g' : Dual ℝ E := g - s • t
    have gv : ∀ y, g' y = g y - s * t y := fun y => rfl
    have := zmax {i | i ∈ A ∧ g' (x i) = 0} ⟨g', fun i hi => by
      rw [gv]
      rcases lt_or_ge 0 (t (x i)) with q | q
      · have := imin i ⟨hi, q⟩
        rw [le_div_iff₀ q] at this
        linarith
      · have := mul_nonneg s0 (neg_nonneg.2 q)
        linarith [g0 i hi], by rw [gv, tz]; linarith, rfl⟩
    refine absurd this (not_le.2 (Set.ncard_lt_ncard ⟨fun i hi => ⟨hi.1, by rw [gv, hi.2, tZ i hi]; simp⟩, fun q => ?_⟩ (Set.toFinite _)))
    have i0Z : i0 ∈ Z := q ⟨hi0, by rw [gv, hs, div_mul_cancel₀ _ hi1.ne', sub_self]⟩
    rw [tZ i0 i0Z] at hi1; exact lt_irrefl _ hi1

/-- no further faces: induction on the dimension of τ -/
theorem no_more (h : Pat p Zf x φ) : ∀ (n : ℕ) (τ : Set V), τ.ncard = n → Vf p τ → ∀ G, Vf x G → G ⊆ τ → Vf p G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ hn hτ G hG hs
  by_cases e : G = τ
  · rw [e]; exact hτ
  have ih' : ∀ A, Vf p A → A ⊂ τ → ∀ G, Vf x G → G ⊆ A → Vf p G := fun A hA h1 => ih A.ncard (by rw [← hn]; exact Set.ncard_lt_ncard h1 (Set.toFinite _)) A rfl hA
  obtain ⟨A, h1, h2, h3⟩ := in_prescribed h hτ ih' hG (lt_of_le_of_ne hs e)
  exact ih' A h1 h2 G hG h3

theorem same_faces (h : Pat p Zf x φ) (Z : Set V) : Vf x Z ↔ Vf p Z := ⟨fun hZ => no_more h _ Set.univ rfl (vf_univ _) Z hZ (Set.subset_univ _), prescribed h⟩

end ridges

section real

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- THE SLICE Λ = 1 of the cone on the rows, in the coordinates x_1/Λ, ..., x_d/Λ of the flag, realizes P, and m is a slack matrix of it -/
theorem slice [Finite V] (hv : IsPolytope v) {t : Fin (d + 2) → Set V} (F : CFlag v t) {a : Fin (d + 1) → V} {g : Fin (d + 1) → Fac v} (A : Along v t a g) {m : V × Fac v → ℝ} (p : Pos v m) (hd : finrank ℝ (R m) ≤ d + 1) :
    ∃ (w : PT4.G.Real v) (Q : R m ≃ₗ[ℝ] Eh d) (c : V → ℝ), (∀ i, 0 < c i ∧ Q (xr m i) = c i • ((1, w.1 i) : Eh d)) ∧ IsSlack w.1 m := by
  classical
  have := Fintype.ofFinite V
  have fE : finrank ℝ (R m) = d + 1 := pat_dim hv p hd
  let Λ : Dual ℝ (R m) := ∑ Z, fr m Z
  have Λv : ∀ i, Λ (xr m i) = ∑ Z, m (i, Z) := fun i => by show (∑ Z, fr m Z) (xr m i) = _; rw [LinearMap.sum_apply]; rfl
  have Λ0 : ∀ i, 0 < Λ (xr m i) := fun i => by rw [Λv]; exact row_pos p i
  let L : R m →ₗ[ℝ] Eh d := Λ.prod (LinearMap.pi fun k : Fin d => fr m (g k.succ))
  let G0 : Fin (d + 1) → Dual ℝ (R m) := Fin.cons Λ fun k => fr m (g k.succ)
  have T := (tri fE (fun l => xr m (a l)) G0 (fun k l => by
    refine Fin.cases ?_ (fun k => ?_) k
    · intro hl; exact absurd hl (Fin.not_lt_zero l)
    · intro hl; exact p.zero _ _ (A.tri0 F hl)) (fun k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · exact (Λ0 _).ne'
    · exact (p.pos _ _ (A.out _)).ne')).2.2
  have iL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => T y fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · exact congrArg Prod.fst hy
      · exact congrFun (congrArg Prod.snd hy) k
  let Q : R m ≃ₗ[ℝ] Eh d := LinearEquiv.ofInjectiveOfFinrankEq L iL (by rw [fE, PT4Fin.finrank_Eh])
  let w : V → Fin d → ℝ := fun i k => m (i, g k.succ) / Λ (xr m i)
  have Qe : ∀ i, Q (xr m i) = Λ (xr m i) • ((1, w i) : Eh d) := fun i => by
    refine Prod.ext ?_ (funext fun k => ?_)
    · show Λ (xr m i) = Λ (xr m i) * 1; rw [mul_one]
    · show m (i, g k.succ) = Λ (xr m i) * (m (i, g k.succ) / Λ (xr m i)); rw [mul_div_cancel₀ _ (Λ0 i).ne']
  have Qs : ∀ i, Q.symm (1, w i) = (Λ (xr m i))⁻¹ • xr m i := fun i => by
    rw [LinearEquiv.symm_apply_eq, map_smul, Qe, smul_smul, inv_mul_cancel₀ (Λ0 i).ne', one_smul]
  have FF : ∀ Z, IsFace w Z ↔ IsFace v Z := fun Z => by
    rw [isFace_vf, isFace_vf v, ← same_faces (pat hv p hd)]
    constructor
    · rintro ⟨f, f0, f1⟩
      have e : ∀ i, (f.comp Q.toLinearMap) (xr m i) = Λ (xr m i) * f (1, w i) := fun i => by
        show f (Q (xr m i)) = _; rw [Qe, map_smul, smul_eq_mul]
      exact ⟨f.comp Q.toLinearMap, fun i hi => by rw [e]; exact mul_eq_zero_of_right _ (f0 i hi), fun i hi => by rw [e]; exact mul_pos (Λ0 i) (f1 i hi)⟩
    · rintro ⟨f, f0, f1⟩
      have e : ∀ i, (f.comp Q.symm.toLinearMap) (hom w i) = (Λ (xr m i))⁻¹ * f (xr m i) := fun i => by
        show f (Q.symm (1, w i)) = _; rw [Qs, map_smul, smul_eq_mul]
      exact ⟨f.comp Q.symm.toLinearMap, fun i hi => by rw [e, f0 i hi, mul_zero], fun i hi => by rw [e]; exact mul_pos (inv_pos.2 (Λ0 i)) (f1 i hi)⟩
  have sp : Submodule.span ℝ (Set.range fun i => ((1, w i) : Eh d)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h1 : Q.symm y ∈ Submodule.span ℝ (Set.range (xr m)) := by rw [xr_span]; trivial
    have h2 : Submodule.span ℝ (Set.range (xr m)) ≤ (Submodule.span ℝ (Set.range fun i => ((1, w i) : Eh d))).comap Q.toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      show Q (xr m i) ∈ Submodule.span ℝ (Set.range fun i => ((1, w i) : Eh d))
      rw [Qe]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h3 := h2 h1
    rw [Submodule.mem_comap] at h3
    simpa using h3
  refine ⟨⟨w, ⟨PT4Fin.affine_of_span _ sp, PT4Fin.convexIndependent_of_faces _ fun i => (FF _).2 (PT4Fin.face_vertex v hv.2 _)⟩, fun Z => ?_⟩, Q, fun i => Λ (xr m i), fun i => ⟨Λ0 i, Qe i⟩, fun i => Λ (xr m i), fun Z => (fr m Z).comp Q.symm.toLinearMap, Λ0, fun i Z => ?_⟩
  · rw [show (Equiv.refl V) '' Z = Z by simp]; exact (FF Z).symm
  · show m (i, Z) = Λ (xr m i) * fr m Z (Q.symm (1, w i))
    rw [Qs, map_smul, smul_eq_mul, mul_inv_cancel_left₀ (Λ0 i).ne']; rfl

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem slack2 [Fintype V] {n : ℕ} {v : V → Fin (n + 1) → ℝ} (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) {k : Fac v → V} (hk : ∀ g, k g ∉ g.1)
    {t : Fin (n + 1 + 2) → Set V} (F : CFlag v t) {a : Fin (n + 1 + 1) → V} {g : Fin (n + 1 + 1) → Fac v} (A : Along v t a g) {m : V × Fac v → ℝ} (hm : m ∈ NF v T) :
    ∃ (w : PT4.G.Real v) (B : Eh (n + 1) ≃ₗ[ℝ] (Fin (n + 1 + 1) → ℝ)) (c : V → ℝ), (∀ i, 0 < c i ∧ B (1, w.1 i) = c i • fun j => m (i, g j)) ∧
      (∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, m (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)) ∧
      ∀ m' ∈ NF v T, (∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, m' (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)) → m' = m := by
  obtain ⟨w, Q, c, h1, h2⟩ := slice hv F A hm.1 (NF.dim hm)
  have iL : Function.Injective (LinearMap.pi fun k => fr m (g k)) := by
    rw [injective_iff_map_eq_zero]; exact fun y hy => (A.li hv F hm.1 (NF.dim hm)).2.2 y fun k => congrFun hy k
  let L : R m ≃ₗ[ℝ] (Fin (n + 1 + 1) → ℝ) := LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.pi fun k => fr m (g k)) iL (by rw [pat_dim hv hm.1 (NF.dim hm), finrank_fin_fun])
  have sM := Mw_slack w hk
  refine ⟨w, Q.symm.trans L, fun i => (c i)⁻¹, fun i => ⟨inv_pos.2 (h1 i).1, ?_⟩, (slack_scale hv w w sM.1 hm.1 sM.2 h2).1 (PT4.G.proj_refl _), fun m' hm' ⟨r, s, r0, s0, e⟩ => ?_⟩
  · show L (Q.symm (1, w.1 i)) = _
    have : Q.symm (1, w.1 i) = (c i)⁻¹ • xr m i := by rw [LinearEquiv.symm_apply_eq, map_smul, (h1 i).2, smul_smul, inv_mul_cancel₀ (h1 i).1.ne', one_smul]
    rw [this, map_smul]; rfl
  · have s' : IsSlack w.1 m' := by
      obtain ⟨k0, b, k1, hb⟩ := sM.2
      refine ⟨fun i => r i * k0 i, fun Z => s Z • b Z, fun i => mul_pos (r0 i) (k1 i), fun i Z => ?_⟩
      rw [e, hb]; show _ = r i * k0 i * (s Z * b Z (1, w.1 i)); ring
    exact slack_unique hT w hm'.1 hm.1 s' h2 hm'.2.2 hm.2.2

end real

end MarkedFacetsShort.SlackRealization
