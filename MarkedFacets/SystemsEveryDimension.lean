/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointEveryDimension
public import Library.Mirror.FinFold

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Printed (Section 12.1): "Let E = ℝ^(d+1), and let (F_1, …, F_m) be a system of m ≥ 2 facets with forms ℓ_j. Section 8.1 holds with d, d-1 and d+1 in place of 4, 3 and 5: the systems are the lists of vertices of m
pairwise disjoint facets of d-polytopes, and the ℓ_j are unique up to positive factors."
Printed (Section 1.5): "The systems are the same as the lists of vertices of m disjoint facets of 4-polytopes (Section 8.1)."
Printed (Section 8.1, for d = 4): "F_1, …, F_m are pairwise disjoint facets of some 4-polytope if and only if there are linear forms ℓ_1, …, ℓ_m with (sys)", that is, ℓ_j = 0 on F_j and ℓ_i > 0 on F_j for i ≠ j. "The form ℓ_j is
unique up to a positive factor." Section 12.1 says this for every d.

=== HAND PROOF
(1) `form_multiple`. Let the vectors g(v) of ℝ^(n+1) span a space of dimension n, let l be a form that is 0 on them, and let l(z) ≠ 0. The kernel of l has dimension n and contains the span, so it is the span. A form q that is 0 on
all g(v) is 0 on the kernel of l. For each x the vector x - (l(x)/l(z)) z is in this kernel, so q(x) = (q(z)/l(z)) l(x).

(2) `position_forms_unique_every_dimension`. Let i ≠ j and let z be a vector of F_i; it exists, because F_i spans a space of dimension d ≥ 1. By (1) l'_j = t l_j with t = l'_j(z)/l_j(z) > 0. Conversely positive multiples of position
forms are position forms.

(3) `lift_face`. Let q be a form that is 0 on the vectors of Z in F_j and positive on the other vectors of F_j. On the vectors x outside F_j the form l_j is positive. There are finitely many of them, so for N large q + N l_j is positive
at all of them; on F_j it is q. So Z is a face of the list of all vectors of the system.

(4) `cone_of_system`. Let F be a system, and let x be the list of all its vectors. A form that is 0 on x is by (1) a multiple c l_j; its value at a vector of another facet is 0, so c = 0. So x spans ℝ^(d+1). By (3), for Z = ∅ and for
Z = {v}, the empty set and each single vector are faces. By (3) for Z = F_j the list F_j is a face; it is not all of x. If a face Z' ≠ x contains F_j, then its form is c l_j by (1), c ≠ 0, and so Z' = F_j. So F_j is a
facet. By (3), and by restriction of a form to F_j, the faces of F_j are the sets Z ⊆ F_j that are faces of x.

(5) `polytope_of_cone`. A form that is positive on x gives a chart: a linear bijection takes the vectors of x to positive multiples of the vectors (1, w_u) for the vertices w_u of a d-polytope (`PT4.Pu3.chart` of the library). Faces go
to faces, so facets go to facets.

(6) `system_of_polytope`. Let F_j be, up to one linear bijection T and positive factors, the vertices of pairwise disjoint facets of a d-polytope w. A facet of w spans a space of dimension d in ℝ × ℝ^d, and the faces of w in the facet are the
faces of its list (`PT4.Dw.mkd_facet`, `PT4.Dw.facA_of` of the library). The affine function of the facet F_j, carried by T, is 0 on F_j and positive on all other vertices of w, so on each F_i with i ≠ j.

=== FIDELITY
* `position_forms_unique_every_dimension`: the second printed clause. It is an equivalence: the other position forms are exactly the positive multiples. Difference: d ≥ 1 in place of d ≥ 4, so it is stronger.
* `systems_every_dimension`: the first printed clause, with a d-polytope in ℝ^d in the words of Challenge.lean. The facets lie in ℝ^(d+1) as vectors, so "are the vertices" means: one linear bijection of ℝ × ℝ^d onto ℝ^(d+1) takes each
(1, w) to a positive multiple of the vector. This is the convention of the paper (Section 1.5: a point x becomes the vector (x, 1), vectors count up to positive factors). Lean puts the coordinate 1 first.
`IsSystem` carries the face lists L_j of the facets; so the right side says also that L_j is the list of the faces of w in the facet. Difference: d ≥ 1 in place of d ≥ 4.
* `systems_every_dimension_cones`: the same with a d-polytope cone in ℝ^(d+1), as in Section 2.1 of the paper. Here the vertex vectors of the facets are equal to the vectors of the lists, with no factor and no linear bijection.
* `which_lists_every_dimension`: the printed sentence of Section 8.1 for every d ≥ 1: for given lists that each have the vertices of a (d-1)-polytope, a d-polytope exists if and only if the forms exist.
The number m of the facets is the number of the elements of the finite set J, and m ≥ 2. All lists are finite.
No cited theorem. No hypothesis but the listed ones.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `position_forms_unique_every_dimension`, `systems_every_dimension`, `systems_every_dimension_cones`, `which_lists_every_dimension` SAME.
-/

open Module Matrix

namespace MarkedFacets.Marked.EveryDimension

open MarkedFacets.Challenge (IsPolytope IsFace IsFacet)

/-! ## Cones over `d`-polytopes -/

/-- `Z` is the set of the names of the vertices of a face of the cone with the vertices `x`: the zero set of a linear form that is `≥ 0` on `x`. -/
def IsConeFace {n : ℕ} {W : Type} (x : W → Fin n → ℝ) (Z : Set W) : Prop := ∃ q : Fin n → ℝ, (∀ w ∈ Z, q ⬝ᵥ x w = 0) ∧ ∀ w, w ∉ Z → 0 < q ⬝ᵥ x w

/-- The vectors `x` of `ℝ^(d+1)` are the vertices of a `d`-polytope, as a cone: they span `ℝ^(d+1)`, and the empty set and each single vector are faces. -/
structure IsPolytopeCone (d : ℕ) {W : Type} (x : W → Fin (d + 1) → ℝ) : Prop where
  rank : finrank ℝ (Submodule.span ℝ (Set.range x)) = d + 1
  pointed : IsConeFace x ∅
  vertices : ∀ w, IsConeFace x {w}

/-- `Z` is the set of the names of the vertices of a facet of the cone: a maximal proper face. -/
def IsConeFacet {n : ℕ} {W : Type} (x : W → Fin n → ℝ) (Z : Set W) : Prop := IsConeFace x Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsConeFace x Z' → Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z

section
variable {J : Type} {V : J → Type} {d : ℕ}

/-- The lists `F j`, with the face lists `L j`, are the vertices of pairwise disjoint facets of one `d`-polytope `w` in `ℝ^d`: one linear bijection takes the vectors `(1, w (e j v))` to positive multiples of the
vectors `F j v`, and `L j` is the list of the faces of `w` in the facet `j`. -/
def AreDisjointFacetsOfAPolytope (d : ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (w : U → Fin d → ℝ) (e : ∀ j, V j → U), IsPolytope w ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsFacet w (Set.range (e j))) ∧ (∀ j Z, IsFace w (e j '' Z) ↔ Z ∈ L j) ∧
    ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w (e j v)) = k j v • F j v

/-- The lists `F j`, with the face lists `L j`, are the vertices of pairwise disjoint facets of one `d`-polytope cone in `ℝ^(d+1)`. -/
def AreDisjointFacetsOfACone (d : ℕ) (L : ∀ j, Set (Set (V j))) (F : ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (x : U → Fin (d + 1) → ℝ) (e : ∀ j, V j → U), IsPolytopeCone d x ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsConeFacet x (Set.range (e j))) ∧ (∀ j Z, IsConeFace x (e j '' Z) ↔ Z ∈ L j) ∧ ∀ j v, x (e j v) = F j v

/-! ## Forms -/

/-- Each linear form on `ℝ^n` is the product with one vector. -/
lemma form_dot {n : ℕ} (f : Dual ℝ (Fin n → ℝ)) : ∃ q : Fin n → ℝ, ∀ z, f z = q ⬝ᵥ z :=
  ⟨fun i => f (Pi.single i 1), fun z => by
    conv_lhs => rw [pi_eq_sum_univ' z, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]⟩

/-- Step (1). If the vectors `g` span a space of dimension `n` in `ℝ^(n+1)` and the form `l ≠ 0` is `0` on `g`, then each form that is `0` on `g` is a multiple of `l`. -/
lemma form_multiple {n : ℕ} {A : Type} {g : A → Fin (n + 1) → ℝ} (r : finrank ℝ (Submodule.span ℝ (Set.range g)) = n) {l q z : Fin (n + 1) → ℝ} (h0 : ∀ v, l ⬝ᵥ g v = 0) (hz : l ⬝ᵥ z ≠ 0)
    (h1 : ∀ v, q ⬝ᵥ g v = 0) : q = ((q ⬝ᵥ z) / (l ⬝ᵥ z)) • l := by
  let lf : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ l
  let qf : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ q
  have hz' : lf z ≠ 0 := hz
  have sp : Submodule.span ℝ (Set.range g) = LinearMap.ker lf := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact h0 v)) ?_
    have rk := lf.finrank_range_add_finrank_ker
    have : LinearMap.range lf = ⊤ := LinearMap.range_eq_top.2 fun t => ⟨(t / lf z) • z, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz']⟩
    rw [this, finrank_top] at rk
    simp at rk; omega
  have le : LinearMap.ker lf ≤ LinearMap.ker qf := sp ▸ Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact h1 v)
  refine dotProduct_eq _ _ fun x => ?_
  have m : x - (lf x / lf z) • z ∈ LinearMap.ker lf := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz', sub_self]
  have k := le m
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at k
  have k' : q ⬝ᵥ x = l ⬝ᵥ x / l ⬝ᵥ z * q ⬝ᵥ z := k
  rw [k', smul_dotProduct, smul_eq_mul]; ring

/-- The vertex list of a polytope of dimension `d - 1 ≥ 0` is not empty. -/
lemma IsFacetList.nonempty (hd : 1 ≤ d) {A : Type} {L : Set (Set A)} {g : A → Fin (d + 1) → ℝ} (h : IsFacetList d L g) : Nonempty A := by
  by_contra q
  rw [not_nonempty_iff] at q
  have := h.rank
  rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot] at this
  omega

/-- **Sections 8.1 and 12.1, for every `d`: "the `ℓ_j` are unique up to positive factors".** Let `F` be a system of at least two facets of `d`-polytopes, and let `l` be position forms of `F`. The lists of position forms of `F` are
exactly the lists `t j • l j` with positive numbers `t j`.
Hand proof: steps (1) and (2) at the head of the file. The vectors of `F j` span a hyperplane, so a form that is `0` on them is a multiple of `l j`; the factor is positive, because both forms are positive at a vector of another facet.
Fidelity: the printed clause, for `d ≥ 1` in place of `d ≥ 4`, and with the trivial converse. -/
theorem position_forms_unique_every_dimension [Fintype J] (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsSystem d L F) {l : J → Fin (d + 1) → ℝ}
    (h : ArePositionForms F l) (l' : J → Fin (d + 1) → ℝ) : ArePositionForms F l' ↔ ∃ t : J → ℝ, ∀ j, 0 < t j ∧ l' j = t j • l j := by
  constructor
  · intro h'
    have key : ∀ j, ∃ t : ℝ, 0 < t ∧ l' j = t • l j := fun j => by
      obtain ⟨i, ij⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j
      obtain ⟨v⟩ := (hF.1 i).nonempty hd
      have p := h.2 j i ij.symm v
      exact ⟨_, div_pos (h'.2 j i ij.symm v) p, form_multiple (hF.1 j).rank (h.1 j) p.ne' (h'.1 j)⟩
    choose t ht using key
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨fun j v => ?_, fun i j ij v => ?_⟩
    · rw [(ht j).2, smul_dotProduct, h.1 j v, smul_zero]
    · rw [(ht i).2, smul_dotProduct, smul_eq_mul]; exact mul_pos (ht i).1 (h.2 i j ij v)

/-! ## From a system to a cone -/

/-- Step (3). A face of one facet is a face of the list of all vectors of the system. -/
lemma lift_face [Fintype J] [∀ j, Fintype (V j)] {F : ∀ j, V j → Fin (d + 1) → ℝ} {l : J → Fin (d + 1) → ℝ} (P : ArePositionForms F l) (j : J) {Z : Set (V j)} (h : IsConeFace (F j) Z) :
    IsConeFace (fun u : Σ j, V j => F u.1 u.2) (Sigma.mk j '' Z) := by
  classical
  obtain ⟨q, h0, h1⟩ := h
  let x : (Σ j, V j) → Fin (d + 1) → ℝ := fun u => F u.1 u.2
  have ln : ∀ u, 0 ≤ l j ⬝ᵥ x u := fun ⟨i, v⟩ => by
    by_cases q : j = i
    · subst q; exact (P.1 j v).ge
    · exact (P.2 j i q v).le
  let N : ℝ := 1 + ∑ u, |q ⬝ᵥ x u| / (l j ⬝ᵥ x u)
  have val : ∀ u, (q + N • l j) ⬝ᵥ x u = q ⬝ᵥ x u + N * (l j ⬝ᵥ x u) := fun u => by rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  refine ⟨q + N • l j, ?_, fun ⟨i, v⟩ ne => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    show (q + N • l j) ⬝ᵥ x ⟨j, v⟩ = 0
    rw [val]; show q ⬝ᵥ F j v + N * (l j ⬝ᵥ F j v) = 0
    rw [h0 v hv, P.1]; ring
  · show 0 < (q + N • l j) ⬝ᵥ x ⟨i, v⟩
    rw [val]; show 0 < q ⬝ᵥ F i v + N * (l j ⬝ᵥ F i v)
    by_cases ij : j = i
    · subst ij
      rw [P.1, mul_zero, add_zero]; exact h1 v fun hv => ne ⟨v, hv, rfl⟩
    · have d0 := P.2 j i ij v
      have le : |q ⬝ᵥ F i v| / (l j ⬝ᵥ F i v) ≤ ∑ u, |q ⬝ᵥ x u| / (l j ⬝ᵥ x u) :=
        Finset.single_le_sum (f := fun u => |q ⬝ᵥ x u| / (l j ⬝ᵥ x u)) (fun u _ => div_nonneg (abs_nonneg _) (ln u)) (Finset.mem_univ (⟨i, v⟩ : Σ j, V j))
      rw [div_le_iff₀ d0] at le
      have := neg_abs_le (q ⬝ᵥ F i v)
      have e : N * (l j ⬝ᵥ F i v) = l j ⬝ᵥ F i v + (∑ u, |q ⬝ᵥ x u| / (l j ⬝ᵥ x u)) * (l j ⬝ᵥ F i v) := by simp only [N]; ring
      rw [e]; linarith

/-- Step (4). A system of at least two facets is a list of pairwise disjoint facets of the cone that all its vectors span. -/
lemma cone_of_system [Fintype J] [∀ j, Fintype (V j)] (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} (hF : IsSystem d L F) : AreDisjointFacetsOfACone d L F := by
  obtain ⟨K, l, P⟩ := hF
  have nV : ∀ j, Nonempty (V j) := fun j => (K j).nonempty hd
  have oth : ∀ j : J, ∃ i, i ≠ j := fun j => Fintype.exists_ne_of_one_lt_card (by omega) j
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have mul : ∀ j (q : Fin (d + 1) → ℝ), (∀ v, q ⬝ᵥ F j v = 0) → ∃ c : ℝ, q = c • l j := fun j q h => by
    obtain ⟨i, hi⟩ := oth j
    obtain ⟨v⟩ := nV i
    exact ⟨_, form_multiple (K j).rank (P.1 j) (P.2 j i hi.symm v).ne' h⟩
  have sp : Submodule.span ℝ (Set.range fun u : Σ j, V j => F u.1 u.2) = ⊤ := by
    refine PT4.Pu3.span_of_forms _ fun f hf => ?_
    obtain ⟨q, hq⟩ := form_dot f
    obtain ⟨c, rfl⟩ := mul j0 q fun v => by rw [← hq]; exact hf ⟨j0, v⟩
    obtain ⟨i, hi⟩ := oth j0
    obtain ⟨v⟩ := nV i
    have a := hf ⟨i, v⟩
    rw [hq, smul_dotProduct, smul_eq_mul] at a
    have c0 : c = 0 := (mul_eq_zero.1 a).resolve_right (P.2 j0 i hi.symm v).ne'
    refine LinearMap.ext fun z => ?_
    rw [hq, c0, zero_smul, zero_dotProduct]; rfl
  refine ⟨Σ j, V j, inferInstance, fun u => F u.1 u.2, fun j v => ⟨j, v⟩, ⟨by rw [sp, finrank_top]; simp, ?_, fun ⟨j, v⟩ => ?_⟩, fun j => sigma_mk_injective,
    fun i j ij v v' q => ij (congrArg Sigma.fst q), fun j => ⟨?_, ?_, ?_⟩, fun j Z => ⟨?_, fun h => lift_face P j (((K j).faces Z).1 h)⟩, fun j v => rfl⟩
  · have := lift_face P j0 (((K j0).faces ∅).1 (K j0).pointed)
    rwa [Set.image_empty] at this
  · have := lift_face P j (((K j).faces {v}).1 ((K j).vertices v))
    rwa [Set.image_singleton] at this
  · have := lift_face (Z := Set.univ) P j ⟨0, fun v _ => zero_dotProduct _, fun v h => absurd trivial h⟩
    rwa [Set.image_univ] at this
  · intro q
    obtain ⟨i, hi⟩ := oth j
    obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q ⟨i, (nV i).some⟩
    exact hi (congrArg Sigma.fst hv).symm
  · rintro Z' ⟨q, q0, q1⟩ n s
    obtain ⟨c, rfl⟩ := mul j q fun v => q0 ⟨j, v⟩ (s ⟨v, rfl⟩)
    obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 n
    have c0 : c ≠ 0 := by
      rintro rfl
      have := q1 u hu
      rw [zero_smul, zero_dotProduct] at this; exact lt_irrefl _ this
    refine Set.Subset.antisymm (fun ⟨i, v⟩ hw => ?_) s
    have a := q0 _ hw
    rw [smul_dotProduct, smul_eq_mul] at a
    by_cases ij : j = i
    · subst ij; exact ⟨v, rfl⟩
    · exact absurd ((mul_eq_zero.1 a).resolve_left c0) (P.2 j i ij v).ne'
  · rintro ⟨q, q0, q1⟩
    refine ((K j).faces Z).2 ⟨q, fun v hv => q0 _ ⟨v, hv, rfl⟩, fun v hv => q1 ⟨j, v⟩ ?_⟩
    rintro ⟨v', h', e⟩
    exact hv (sigma_mk_injective e ▸ h')

/-! ## From a cone to a polytope -/

lemma coneFace_iff {n : ℕ} {W : Type} {x : W → Fin n → ℝ} {Z : Set W} : IsConeFace x Z ↔ PT4.Pu3.HF x Z := by
  constructor
  · rintro ⟨q, a, b⟩
    refine PT4.Pu3.HF.mk' (dotProductBilin ℝ ℝ q) (fun i => ?_) fun i => ⟨fun h => ?_, fun h => a i h⟩
    · by_cases h : i ∈ Z
      · exact (a i h).ge
      · exact (b i h).le
    · by_contra k; exact (b i k).ne' h
  · intro h
    obtain ⟨f, a, b⟩ := h.form
    obtain ⟨q, hq⟩ := form_dot f
    exact ⟨q, fun w hw => by rw [← hq]; exact (b w).2 hw, fun w hw => by rw [← hq]; exact lt_of_le_of_ne (a w) fun k => hw ((b w).1 k.symm)⟩

/-- Step (5). Facets of a `d`-polytope cone are facets of a `d`-polytope. -/
lemma polytope_of_cone {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} (h : AreDisjointFacetsOfACone d L F) : AreDisjointFacetsOfAPolytope d L F := by
  obtain ⟨U, fU, x, e, X, h1, h2, h3, h4, h5⟩ := h
  have n1 : finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by simp
  have HX : PT4.Pu3.HP x := ⟨Submodule.eq_top_of_finrank_eq (X.rank.trans n1.symm), fun i => coneFace_iff.1 (X.vertices i), coneFace_iff.1 X.pointed⟩
  obtain ⟨A, c, w, hw, hA⟩ := PT4.Pu3.chart n1 x HX
  have fc : ∀ Z, IsFace w Z ↔ IsConeFace x Z := fun Z => (PT4.Pu3.face_hf w Z).trans ((PT4.Pu3.hf_map x _ A c hA Z).symm.trans coneFace_iff.symm)
  refine ⟨U, fU, w, e, hw, h1, h2, fun j => ⟨(fc _).2 (h3 j).1, (h3 j).2.1, fun Z' hZ s => ?_⟩, fun j Z => (fc _).trans (h4 j Z), A.symm, fun j v => (c (e j v))⁻¹, fun j v => ⟨inv_pos.2 (hA _).1, ?_⟩⟩
  · by_cases n : Z' = Set.univ
    · exact .inr n
    · exact .inl ((h3 j).2.2 Z' ((fc _).1 hZ) n s)
  · have a : A (F j v) = c (e j v) • ((1, w (e j v)) : ℝ × (Fin d → ℝ)) := by rw [← h5]; exact (hA (e j v)).2
    rw [LinearEquiv.symm_apply_eq, map_smul, a, smul_smul, inv_mul_cancel₀ (hA _).1.ne', one_smul]

/-! ## From a polytope to a system -/

/-- Step (6). Pairwise disjoint facets of a `d`-polytope are a system. -/
lemma system_of_polytope (hd : 1 ≤ d) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} (h : AreDisjointFacetsOfAPolytope d L F) : IsSystem d L F := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨U, fU, w, e, hw, h1, h2, h3, h4, T, k, hT⟩ := h
  have M := PT4.Dw.mkd_facet hw h1 h2 h3
  refine ⟨fun j => facetList_iff.2 (PT4.Dw.facA_of hw (h1 j) (h3 j).1 (M.rk j) (h4 j) T (hT j)), ?_⟩
  choose f f0 f1 using fun j => ((PT4.Pu3.face_hf w _).1 (h3 j).1).form
  choose l hl using fun j => form_dot ((f j).comp T.symm.toLinearMap)
  have val : ∀ i j v, l i ⬝ᵥ F j v = (k j v)⁻¹ * f i (PT4Fin.hom w (e j v)) := fun i j v => by
    have a : F j v = (k j v)⁻¹ • T (1, w (e j v)) := by rw [(hT j v).2, smul_smul, inv_mul_cancel₀ (hT j v).1.ne', one_smul]
    rw [← hl, a, map_smul, smul_eq_mul]
    show _ * f i (T.symm (T (1, w (e j v)))) = _
    rw [T.symm_apply_apply]
  refine ⟨l, fun j v => ?_, fun i j ij v => ?_⟩
  · rw [val, (f1 j _).2 ⟨v, rfl⟩, mul_zero]
  · rw [val]
    refine mul_pos (inv_pos.2 (hT j v).1) (lt_of_le_of_ne (f0 i _) fun q => ?_)
    obtain ⟨v', hv⟩ := (f1 i _).1 q.symm
    exact h2 i j ij v' v hv

/-! ## Which lists are systems -/
variable [Fintype J] [∀ j, Fintype (V j)]

/-- **Sections 1.5 and 12.1, for every `d`: "the systems are the lists of vertices of `m` pairwise disjoint facets of `d`-polytopes".** Let `F j`, `j ∈ J`, be at least two finite lists of vectors of `ℝ^(d+1)`, with sets `L j` of
subsets of their names. Then `F` is a system with the face lists `L j` if and only if there are a `d`-polytope `w` in `ℝ^d` and pairwise disjoint facets of `w` whose vertices are the vectors of the lists `F j`, up to one linear
bijection of `ℝ × ℝ^d` onto `ℝ^(d+1)` and positive factors, and whose faces are the sets in `L j`.
Hand proof: steps (3) to (6) at the head of the file. "Only if": all vectors of the system span a cone, on which a form of a face of `F j` plus a large multiple of `l j` is a form of the same set; a chart makes it a polytope.
"If": the affine function of a facet is `0` on it and positive at all other vertices.
Fidelity: the printed clause, for `d ≥ 1` in place of `d ≥ 4`; "the lists of vertices" is read with the convention of Section 1.5 that points are vectors up to positive factors and projective maps are linear bijections. -/
theorem systems_every_dimension (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} : IsSystem d L F ↔ AreDisjointFacetsOfAPolytope d L F :=
  ⟨fun h => polytope_of_cone (cone_of_system hd J2 h), system_of_polytope hd⟩

/-- **The same with cones**: "the systems are the lists of vertices of `m` pairwise disjoint facets of `d`-polytopes", where a `d`-polytope is a cone in `ℝ^(d+1)`. The vertices of the facets are the vectors `F j v` themselves.
Hand proof: steps (3) to (6) at the head of the file.
Fidelity: the printed clause, for `d ≥ 1` in place of `d ≥ 4`; no positive factors and no linear bijection are needed. -/
theorem systems_every_dimension_cones (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} : IsSystem d L F ↔ AreDisjointFacetsOfACone d L F :=
  ⟨cone_of_system hd J2, fun h => system_of_polytope hd (polytope_of_cone h)⟩

/-- **Section 8.1 for every `d`: "`F_1, …, F_m` are pairwise disjoint facets of some `d`-polytope if and only if there are linear forms `ℓ_1, …, ℓ_m`"** with `ℓ_j = 0` on `F_j` and `ℓ_i > 0` on `F_j` for `i ≠ j`. Here the `F j` are at
least two lists, each with the vertices of a `(d-1)`-polytope with the face list `L j`.
Hand proof: `systems_every_dimension`, because a system is such a list with forms.
Fidelity: the printed claim with `d`, `d - 1`, `d + 1` in place of `4`, `3`, `5`, as Section 12.1 says; `d ≥ 1` in place of `d ≥ 4`. -/
theorem which_lists_every_dimension (hd : 1 ≤ d) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {F : ∀ j, V j → Fin (d + 1) → ℝ} (hF : ∀ j, IsFacetList d (L j) (F j)) :
    AreDisjointFacetsOfAPolytope d L F ↔ ∃ l, ArePositionForms F l :=
  (systems_every_dimension hd J2).symm.trans ⟨fun h => h.2, fun h => ⟨hF, h⟩⟩

end

end MarkedFacets.Marked.EveryDimension
