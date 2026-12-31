/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`realized_composite`. Take the data of Definition 1.5 and put Θ = θ ∘ Θ'. A composition of two homeomorphisms is one. The other clauses are those of the definition.
`compact_bounded_by_one`. A regular function is continuous, so y ↦ F_y is a continuous map from the compact set S, and its image 𝒦 is a compact set of systems with the face lists of F. With U = 1 and k = 1 the system of the vectors
k U F_{j,a,y} is F_y itself, a point of 𝒦. The constants 0 and 1 are explicit functions.
`R_rodrigues`. Let n = (c, z, 0) with c² + z² = 1. Multiply out: R v = a v + (1 - a)⟨n, v⟩ n + b n × v for each v. So for v orthogonal to n, R v = a v + b n × v; the vectors v and n × v are orthogonal and have the same length, so R is the rotation
about n with the cosine a and the sine b, counted in the direction of the right-hand rule. For n = e₁ this is M(a, b), so the direction is that of M.
`two_points_bundle`. (x, y) ↦ (x, y - x) is a homeomorphism from the pairs of different points of ℝ³ onto ℝ³ × (ℝ³ \ {0}), and it keeps the first point. So the projection to the first point is a trivial bundle, over a contractible space, with the fibre ℝ³ \ {0}.
The stereographic map from e₁, st(v) = (v₁, v₂, v₃)/(1 - v₀), is a homeomorphism from S³ \ {e₁} onto ℝ³ that takes -e₁ to 0. So it gives the same for the pairs of different points of S³ \ {e₁}, and the fibre over -e₁ is S³ \ {e₁, -e₁}.
`second_point_null`. Let f map S to S³ \ {±e₁}. If (-e₁, f) is homotopic to a constant in the space of pairs, by (h₁, h₂), then st(h₂) - st(h₁) is a homotopy in ℝ³ \ {0} from a constant to st(f), and st(f) is a positive multiple of the projection
(f₁, f₂, f₃) of f along e₁, so segments join them. Conversely let H be a homotopy in ℝ³ \ {0} from a constant to (f₁, f₂, f₃). Segments join it to st(f); so (0, H) is a homotopy of pairs in ℝ³, and the inverse of the stereographic map takes it to S³ \ {e₁}.

=== FIDELITY
(1) Printed (Definition 1.5 and the sentence after it): "The family is realized if there are a 4-polytope P with disjoint marked facets …, a model θ: S' → S and a homeomorphism Θ': M(P) → S' that is regular in both directions … Θ = θ ∘ Θ'."
Lean: `realized_composite` names P, the marked facets, θ, Θ' and Θ = θ ∘ Θ' together. It gives the words that `realized_homeomorph` leaves out.
(2) Printed (Section 11): "Over a compact set every family is bounded, with U=1 and k=1." Lean: `compact_bounded_by_one` with `IsBoundedBy`, the conditions of Definition 11.1 for given U and k; `isBounded_iff_by` says that a family is bounded if and only if
such U, k and 𝒦 exist.
(3) Printed (Example 8.3): "let R_s(u,w) be the rotation of ℝ³ about the unit vector cos s e₁ + sin s e₂ with cosine u_m and sine w_m." Lean: `R_rodrigues` and `R_rotation`, for all unit vectors (c, z, 0) and all a, b with a² + b² = 1; `R_rotation_s` is the
printed case. `R_axis` and `R_trace` do not give the sign of the sine; this does.
(4) Printed (Example 8.4): "The projection C_2 → C_1 to the first point is a bundle over a contractible space with the fibre S³∖{±e₁}. So the condition (a) of Step 8.c says that c_2-p, projected along c_1-c_0 to ℝ³∖{0}, is homotopic to one constant. This
projection is u, in a constant frame of F_0. The identity of S² is not homotopic to a constant." Lean: `two_points_bundle` (a global trivialization over the first point, with fibre S³ \ {±e₁}, and the base is contractible), `second_point_null` (condition (a), for a
first point that is constantly -e₁, is equivalent to the condition on the projection, for every space S), and `three_points_not_null` (with f = the direction of c₂ - p, for each p on the open segment between c₀ and c₁, condition (a) fails over the sphere).
Reader verdict (the Lean statements were read without the printed text, and then compared with it):
(1) `realized_composite` SAME; it writes the definition out. (2) `compact_bounded_by_one` SAME; `isBounded_iff_by` SAME, it writes the definition out.
(3) `R_rodrigues` and `R_rotation_s` SAME; `R_rotation` STRONGER, for all unit vectors (c, z, 0) and all a, b with a² + b² = 1. They say that R_s is this rotation, and no more.
(4) `two_points_bundle` STRONGER: the bundle is trivial. `second_point_null` STRONGER: for every space S and every map to the fibre. `three_points_not_null` SAME for the claim that condition (a) fails. It does not say that the three
facets are not realized (that is `three_not_realized` in `Examples.lean`), and it has the directions in the coordinates of ℝ⁴ and does not derive them from a joint frame map.

Reader, against the printed text: `R_rotation_s` SAME. `R_rodrigues` STRONGER: the formula for each vector. `R_rotation` STRONGER: for all unit vectors (c, z, 0).
-/

open Module Matrix Topology unitInterval

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples MarkedFacets.Definitions

/-! ## Definition 1.5: the map `Θ = θ ∘ Θ'` -/

/-- **After Definition 1.5.** A realized family has a `4`-polytope `P` with pairwise disjoint marked facets `e j`, a model `θ : S' → S`, a homeomorphism `Θ' : M(P) → S'`, regular in both directions, and the homeomorphism
`Θ = θ ∘ Θ' : M(P) → S`, such that in each realization `w` one linear bijection takes the marked facets to the system over `Θ [w]`. The converse holds too. -/
theorem realized_composite {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : IsRealized F ↔
    ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (ν' : Type) (_ : Fintype ν') (S' : Set (ν' → ℝ)) (θ : S' ≃ₜ S) (Θ' : ShapeSpace P ≃ₜ S') (Θ : ShapeSpace P ≃ₜ S),
      (IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ ∀ j, IsFacet P (Set.range (e j))) ∧ IsModel θ ∧ IsBiregular Θ' ∧ (∀ c, Θ c = θ (Θ' c)) ∧
      ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v := by
  rw [isRealized_iff]
  constructor
  · rintro ⟨U, fU, P, e, s', fs, S', θ, Θ', h1, h2, h3, h4⟩
    exact ⟨U, fU, P, e, s', fs, S', θ, Θ', Θ'.trans θ, h1, h2, h3, fun _ => rfl, h4⟩
  · rintro ⟨U, fU, P, e, s', fs, S', θ, Θ', Θ, h1, h2, h3, h5, h4⟩
    refine ⟨U, fU, P, e, s', fs, S', θ, Θ', h1, h2, h3, fun w => ?_⟩
    rw [← h5]; exact h4 w

/-! ## Definition 11.1: `U = 1` and `k = 1` over a compact set -/

/-- The conditions of Definition 11.1 for the matrices `U` and the factors `k`. -/
def IsBoundedBy {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (U : S → Matrix (Fin 5) (Fin 5) ℝ) (k : S → ∀ j, V j → ℝ) : Prop :=
  (∀ y, (U y).det ≠ 0) ∧ (∀ i n, IsExplicit S fun y => U y i n) ∧ (∀ j v, IsExplicit S fun y => k y j v) ∧ (∀ y j v, 0 < k y j v) ∧
    ∃ K : Set (∀ j, V j → Fin 5 → ℝ), IsCompact K ∧ (∀ x ∈ K, IsSystem L x) ∧ ∀ y, (fun j v => k y j v • (U y *ᵥ F y j v)) ∈ K

theorem isBounded_iff_by {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} : IsBounded L F ↔ ∃ U k, IsBoundedBy L F U k :=
  ⟨fun ⟨U, k, K, h1, h2, h3, h4, h5⟩ => ⟨U, k, h1, h2, h3, h4, K, h5⟩, fun ⟨U, k, h1, h2, h3, h4, K, h5⟩ => ⟨U, k, K, h1, h2, h3, h4, h5⟩⟩

/-- **After Definition 11.1.** Over a compact set every regular family is bounded, with `U = 1` and `k = 1`. -/
theorem compact_bounded_by_one {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} (co : IsCompact S) (hF : IsRegularFamily L F) :
    IsBoundedBy L F (fun _ => 1) fun _ _ _ => 1 := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 co
  have cF : Continuous F := continuous_pi fun j => continuous_pi fun v => continuous_pi fun a => regular_continuous (hF.1 j v a)
  refine ⟨fun _ => by simp, fun i n => .constant ?_, fun j v => .constant isAlgebraic_one, fun _ _ _ => one_pos, Set.range F, isCompact_range cF, ?_, fun y => ⟨y, by simp⟩⟩
  · by_cases h : i = n
    · subst h; rw [Matrix.one_apply_eq]; exact isAlgebraic_one
    · rw [Matrix.one_apply_ne h]; exact isAlgebraic_zero
  · rintro _ ⟨y, rfl⟩; exact hF.2 y

/-! ## Example 8.3: the rotation `R_s` -/

/-- The formula of a rotation about the unit vector `n = (c, z, 0)`. -/
theorem R_rodrigues {c z a b : ℝ} (v : Fin 3 → ℝ) : (c ^ 2 + z ^ 2 = 1) → R c z a b *ᵥ v = a • v + ((1 - a) * (![c, z, 0] ⬝ᵥ v)) • ![c, z, 0] + b • crossProduct ![c, z, 0] v := by
  intro h
  have h' : z ^ 2 = 1 - c ^ 2 := by linarith
  rw [cross_apply]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [R, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Example 8.3.** For `a² + b² = 1` the matrix `R` is the rotation about the unit vector `n = (c, z, 0)` with the cosine `a` and the sine `b`: it is in `SO(3)`, it fixes `n`, and it takes each vector `v` orthogonal to `n` to `a v + b (n × v)`,
where `n × v` is orthogonal to `n` and `v` and has the length of `v`. -/
theorem R_rotation {c z a b : ℝ} (h : c ^ 2 + z ^ 2 = 1) (h' : a ^ 2 + b ^ 2 = 1) : R c z a b ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ R c z a b *ᵥ ![c, z, 0] = ![c, z, 0] ∧
    ∀ v : Fin 3 → ℝ, ![c, z, 0] ⬝ᵥ v = 0 → R c z a b *ᵥ v = a • v + b • crossProduct ![c, z, 0] v ∧ ![c, z, 0] ⬝ᵥ crossProduct ![c, z, 0] v = 0 ∧ v ⬝ᵥ crossProduct ![c, z, 0] v = 0 ∧
      crossProduct ![c, z, 0] v ⬝ᵥ crossProduct ![c, z, 0] v = v ⬝ᵥ v := by
  refine ⟨R_mem h h', R_axis h, fun v hv => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [R_rodrigues v h, hv, mul_zero, zero_smul, add_zero]
  · rw [cross_apply]; simp [dotProduct, Fin.sum_univ_three]; ring
  · rw [cross_apply]; simp [dotProduct, Fin.sum_univ_three]; ring
  · rw [cross_dot_cross, hv, dotProduct_comm v ![c, z, 0], hv, mul_zero, sub_zero, show (![c, z, 0] : Fin 3 → ℝ) ⬝ᵥ ![c, z, 0] = 1 by simp [dotProduct, Fin.sum_univ_three]; linarith, one_mul]

/-- The printed case: the axis `cos s e₁ + sin s e₂`, the cosine `u_m` and the sine `w_m`, for a point `y = (u, w)` of the circle. -/
theorem R_rotation_s (m : ℕ) (s : ℝ) (y : circle) : R (Real.cos s) (Real.sin s) (re m y.1) (im m y.1) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    ∀ v : Fin 3 → ℝ, ![Real.cos s, Real.sin s, 0] ⬝ᵥ v = 0 → R (Real.cos s) (Real.sin s) (re m y.1) (im m y.1) *ᵥ v = re m y.1 • v + im m y.1 • crossProduct ![Real.cos s, Real.sin s, 0] v :=
  have h := R_rotation (Real.cos_sq_add_sin_sq s) (pow_circle y.2 m)
  ⟨h.1, fun v hv => (h.2.2 v hv).1⟩

/-! ## Example 8.4: the bundle -/

/-- The space `S³ \ {e₁}`. -/
abbrev Punct : Type := {v : Fin 4 → ℝ // v ⬝ᵥ v = 1 ∧ v 0 ≠ 1}
/-- The space `𝒞₂` of the pairs of different points of `S³ \ {e₁}`. -/
abbrev TwoPoints : Type := {p : Punct × Punct // p.1 ≠ p.2}
/-- The fibre `S³ \ {e₁, -e₁}`. -/
abbrev Fibre : Type := {v : Fin 4 → ℝ // v ⬝ᵥ v = 1 ∧ v 0 ≠ 1 ∧ v 0 ≠ -1}

theorem sq4 (v : Fin 4 → ℝ) : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by simp [dotProduct, Fin.sum_univ_four]; ring

/-- The stereographic map from `e₁`. -/
noncomputable def ster (v : Punct) : Fin 3 → ℝ := (1 - v.1 0)⁻¹ • ![v.1 1, v.1 2, v.1 3]
/-- The number `|x|²`. -/
def nn (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
theorem nn_nonneg (x : Fin 3 → ℝ) : 0 ≤ nn x := by unfold nn; positivity
/-- Its inverse. -/
noncomputable def sterInv (x : Fin 3 → ℝ) : Punct := ⟨![(nn x - 1) / (nn x + 1), 2 * x 0 / (nn x + 1), 2 * x 1 / (nn x + 1), 2 * x 2 / (nn x + 1)], by
  have h : nn x + 1 ≠ 0 := by have := nn_nonneg x; positivity
  constructor
  · rw [sq4]; simp; field_simp; unfold nn; ring
  · simp; intro e; rw [div_eq_one_iff_eq h] at e; linarith⟩

theorem punct_pos (v : Punct) : 0 < 1 - v.1 0 := by
  have h := v.2.1; rw [sq4] at h
  have : v.1 0 ≤ 1 := by nlinarith [sq_nonneg (v.1 1), sq_nonneg (v.1 2), sq_nonneg (v.1 3)]
  exact sub_pos.2 (lt_of_le_of_ne this v.2.2)

/-- `S³ \ {e₁}` is homeomorphic to `ℝ³`. -/
noncomputable def sterHomeo : Punct ≃ₜ (Fin 3 → ℝ) where
  toFun := ster
  invFun := sterInv
  left_inv v := by
    have p := punct_pos v
    have h := v.2.1; rw [sq4] at h
    have n : nn (ster v) = (1 + v.1 0) / (1 - v.1 0) := by
      simp only [nn, ster, Pi.smul_apply, smul_eq_mul]; simp
      field_simp; linear_combination h
    have n1 : nn (ster v) + 1 = 2 / (1 - v.1 0) := by rw [n]; field_simp; ring
    apply Subtype.ext
    show ![_, _, _, _] = v.1
    rw [n1, n]
    funext i
    fin_cases i <;> simp [ster] <;> field_simp <;> ring
  right_inv x := by
    have h : nn x + 1 ≠ 0 := by have := nn_nonneg x; positivity
    have e : 1 - (nn x - 1) / (nn x + 1) = 2 / (nn x + 1) := by field_simp; ring
    funext i
    fin_cases i <;> simp [ster, sterInv, e] <;> field_simp
  continuous_toFun := by
    have c : ∀ i, Continuous fun v : Punct => v.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
    refine ((continuous_const.sub (c 0)).inv₀ fun v => (punct_pos v).ne').smul (continuous_pi fun i => ?_)
    fin_cases i
    exacts [c 1, c 2, c 3]
  continuous_invFun := by
    have h : ∀ x, nn x + 1 ≠ 0 := fun x => by have := nn_nonneg x; positivity
    have cn : Continuous nn := by unfold nn; fun_prop
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (cn.sub continuous_const).div (cn.add continuous_const) h
    · exact (continuous_const.mul (continuous_apply 0)).div (cn.add continuous_const) h
    · exact (continuous_const.mul (continuous_apply 1)).div (cn.add continuous_const) h
    · exact (continuous_const.mul (continuous_apply 2)).div (cn.add continuous_const) h

/-- The point `-e₁`. -/
def south : Punct := ⟨![-1, 0, 0, 0], by rw [sq4]; simp, by norm_num⟩
theorem ster_south : ster south = 0 := by funext i; fin_cases i <;> simp [ster, south]

theorem fibre_iff (v : Punct) : ster v ≠ 0 ↔ v.1 0 ≠ -1 := by
  rw [← ster_south]; show sterHomeo v ≠ sterHomeo south ↔ _; rw [sterHomeo.injective.ne_iff]
  constructor
  · intro h e
    refine h (Subtype.ext ?_)
    have s := v.2.1; rw [sq4, e] at s
    have h1 : v.1 1 = 0 := by nlinarith [sq_nonneg (v.1 1), sq_nonneg (v.1 2), sq_nonneg (v.1 3)]
    have h2 : v.1 2 = 0 := by nlinarith [sq_nonneg (v.1 1), sq_nonneg (v.1 2), sq_nonneg (v.1 3)]
    have h3 : v.1 3 = 0 := by nlinarith [sq_nonneg (v.1 1), sq_nonneg (v.1 2), sq_nonneg (v.1 3)]
    funext i; fin_cases i; exacts [e, h1, h2, h3]
  · rintro h rfl; exact h rfl

/-- **Example 8.4, the bundle.** The projection `𝒞₂ → 𝒞₁` to the first point is a trivial bundle with the fibre `S³ \ {±e₁}` over a contractible space: there is a homeomorphism from `𝒞₂` onto `𝒞₁ × (S³ \ {±e₁})` that keeps the first point, and it takes
a pair `(-e₁, v)` to `(-e₁, v)`. -/
theorem two_points_bundle : ContractibleSpace Punct ∧ ∃ T : TwoPoints ≃ₜ Punct × Fibre, (∀ p, (T p).1 = p.1.1) ∧ ∀ p, p.1.1 = south → (T p).2.1 = p.1.2.1 := by
  refine ⟨sterHomeo.contractibleSpace, ?_⟩
  let f : TwoPoints → Punct × Fibre := fun p =>
    let v := sterInv (ster p.1.2 - ster p.1.1)
    ⟨p.1.1, ⟨v.1, v.2.1, v.2.2, (fibre_iff v).1 (by rw [show ster v = _ from sterHomeo.right_inv _]; exact sub_ne_zero.2 fun h => p.2 (sterHomeo.injective h.symm))⟩⟩
  let g : Punct × Fibre → TwoPoints := fun q =>
    ⟨(q.1, sterInv (ster ⟨q.2.1, q.2.2.1, q.2.2.2.1⟩ + ster q.1)), fun h => by
      have h' : q.1 = sterInv (ster ⟨q.2.1, q.2.2.1, q.2.2.2.1⟩ + ster q.1) := h
      have := congrArg ster h'
      rw [show ster (sterInv _) = _ from sterHomeo.right_inv _] at this
      exact (fibre_iff ⟨q.2.1, q.2.2.1, q.2.2.2.1⟩).2 q.2.2.2.2 (by simpa using this)⟩
  have cs : Continuous ster := sterHomeo.continuous
  have ci : Continuous sterInv := sterHomeo.symm.continuous
  refine ⟨⟨⟨f, g, fun p => ?_, fun q => ?_⟩, ?_, ?_⟩, fun _ => rfl, fun p hp => ?_⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    show sterInv (ster (sterInv (ster p.1.2 - ster p.1.1)) + ster p.1.1) = p.1.2
    rw [show ster (sterInv _) = _ from sterHomeo.right_inv _, sub_add_cancel]; exact sterHomeo.left_inv _
  · refine Prod.ext rfl (Subtype.ext ?_)
    show (sterInv (ster (sterInv (ster ⟨q.2.1, q.2.2.1, q.2.2.2.1⟩ + ster q.1)) - ster q.1)).1 = q.2.1
    rw [show ster (sterInv _) = _ from sterHomeo.right_inv _, add_sub_cancel_right, show sterInv (ster _) = _ from sterHomeo.left_inv _]
  · have c1 : Continuous fun p : TwoPoints => p.1.1 := continuous_fst.comp continuous_subtype_val
    have c2 : Continuous fun p : TwoPoints => p.1.2 := continuous_snd.comp continuous_subtype_val
    exact c1.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp (ci.comp ((cs.comp c2).sub (cs.comp c1)))) _)
  · have c1 : Continuous fun q : Punct × Fibre => (⟨q.2.1, q.2.2.1, q.2.2.2.1⟩ : Punct) := Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _
    exact Continuous.subtype_mk (continuous_fst.prodMk (ci.comp ((cs.comp c1).add (cs.comp continuous_fst)))) _
  · show (sterInv (ster p.1.2 - ster p.1.1)).1 = _
    rw [hp, ster_south, sub_zero, show sterInv (ster _) = _ from sterHomeo.left_inv _]

/-- A map `g` to `X` is joined to one constant by a continuous homotopy. -/
def JoinedToConstant {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (g : S → X) : Prop := ∃ (H : unitInterval × S → X) (c : X), Continuous H ∧ (∀ y, H (0, y) = c) ∧ ∀ y, H (1, y) = g y

/-- The space `ℝ³ \ {0}`. -/
abbrev Nonzero : Type := {x : Fin 3 → ℝ // x ≠ 0}

theorem proj_ne (v : Fibre) : ![v.1 1, v.1 2, v.1 3] ≠ 0 := fun h => by
  have h1 := congrFun h 0; have h2 := congrFun h 1; have h3 := congrFun h 2
  simp at h1 h2 h3
  have s := v.2.1; rw [sq4, h1, h2, h3] at s
  have : (v.1 0 - 1) * (v.1 0 + 1) = 0 := by linear_combination s
  rcases mul_eq_zero.1 this with k | k
  · exact v.2.2.1 (by linarith)
  · exact v.2.2.2 (by linarith)

/-- The projection of `S³ \ {±e₁}` to `ℝ³ \ {0}` along `e₁`. -/
def along (v : Fibre) : Nonzero := ⟨![v.1 1, v.1 2, v.1 3], proj_ne v⟩

/-- **Example 8.4, condition (a).** Let the first point be `-e₁` for all `y ∈ S`, and the second point `f y ∈ S³ \ {±e₁}`. The map `y ↦ (-e₁, f y)` to `𝒞₂` is homotopic to one constant if and only if the projection of `f` along `e₁` to `ℝ³ \ {0}` is. -/
theorem second_point_null {S : Type} [TopologicalSpace S] {f : S → Fibre} (cf : Continuous f) :
    JoinedToConstant (fun y => (⟨(south, ⟨(f y).1, (f y).2.1, (f y).2.2.1⟩), fun h => (f y).2.2.2 (by rw [← show south.1 0 = (f y).1 0 from congrFun (congrArg Subtype.val h) 0]; rfl)⟩ : TwoPoints)) ↔ JoinedToConstant fun y => along (f y) := by
  have cs : Continuous ster := sterHomeo.continuous
  have ci : Continuous sterInv := sterHomeo.symm.continuous
  have fc : ∀ i, Continuous fun y => (f y).1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp cf)
  let pf : S → Punct := fun y => ⟨(f y).1, (f y).2.1, (f y).2.2.1⟩
  have pp : ∀ y, 0 < 1 - (f y).1 0 := fun y => punct_pos (pf y)
  -- scaling homotopies in ℝ³ \ {0}
  have scale : ∀ (a b : S → ℝ) (g : S → Fin 3 → ℝ), Continuous a → Continuous b → Continuous g → (∀ y, 0 < a y) → (∀ y, 0 < b y) → ∀ (g0 : ∀ y, g y ≠ 0) (ga : ∀ y, a y • g y ≠ 0) (gb : ∀ y, b y • g y ≠ 0),
      JoinedToConstant (fun y => (⟨a y • g y, ga y⟩ : Nonzero)) → JoinedToConstant fun y => (⟨b y • g y, gb y⟩ : Nonzero) := by
    rintro a b g ca cb cg a0 b0 g0 ga gb ⟨H, c, cH, H0, H1⟩
    have t : ∀ x : unitInterval × S, 0 < (1 - (x.1 : ℝ)) + x.1 * (b x.2 / a x.2) := fun x => by
      have h1 := x.1.2.1; have h2 := x.1.2.2; have h3 := div_pos (b0 x.2) (a0 x.2)
      rcases h1.eq_or_lt with q | q
      · rw [← q]; norm_num
      · have := mul_pos q h3; linarith
    refine ⟨fun x => ⟨((1 - (x.1 : ℝ)) + x.1 * (b x.2 / a x.2)) • (H x).1, smul_ne_zero (t x).ne' (H x).2⟩, c, ?_, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩
    · have s : Continuous fun x : unitInterval × S => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      exact Continuous.subtype_mk (((continuous_const.sub s).add (s.mul ((cb.comp continuous_snd).div (ca.comp continuous_snd) fun x => (a0 _).ne'))).smul (continuous_subtype_val.comp cH)) _
    · show ((1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) * _) • (H (0, y)).1 = _; rw [H0]; simp
    · show ((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * (b y / a y)) • (H (1, y)).1 = _
      rw [H1]
      show _ • (a y • g y) = b y • g y
      rw [smul_smul]; congr 1; simp [div_mul_cancel₀ _ (a0 y).ne']
  let g : S → Fin 3 → ℝ := fun y => ![(f y).1 1, (f y).1 2, (f y).1 3]
  have cg : Continuous g := continuous_pi fun i => by fin_cases i; exacts [fc 1, fc 2, fc 3]
  have g0 : ∀ y, g y ≠ 0 := fun y => proj_ne (f y)
  let a : S → ℝ := fun y => (1 - (f y).1 0)⁻¹
  have a0 : ∀ y, 0 < a y := fun y => inv_pos.2 (pp y)
  have ca : Continuous a := (continuous_const.sub (fc 0)).inv₀ fun y => (pp y).ne'
  have ga : ∀ y, a y • g y ≠ 0 := fun y => smul_ne_zero (a0 y).ne' (g0 y)
  have g1 : ∀ y, (1 : ℝ) • g y ≠ 0 := fun y => by rw [one_smul]; exact g0 y
  have e1 : (fun y => along (f y)) = fun y => (⟨(1 : ℝ) • g y, g1 y⟩ : Nonzero) := funext fun y => Subtype.ext (one_smul ℝ (g y)).symm
  rw [e1]
  constructor
  · rintro ⟨H, c, cH, H0, H1⟩
    refine scale a (fun _ => 1) g ca continuous_const cg a0 (fun _ => one_pos) g0 ga g1 ?_
    refine ⟨fun x => ⟨ster (H x).1.2 - ster (H x).1.1, sub_ne_zero.2 fun h => (H x).2 (sterHomeo.injective h.symm)⟩, ⟨ster c.1.2 - ster c.1.1, sub_ne_zero.2 fun h => c.2 (sterHomeo.injective h.symm)⟩, ?_, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩
    · exact Continuous.subtype_mk ((cs.comp (continuous_snd.comp (continuous_subtype_val.comp cH))).sub (cs.comp (continuous_fst.comp (continuous_subtype_val.comp cH)))) _
    · show ster (H (0, y)).1.2 - ster (H (0, y)).1.1 = _; rw [H0]
    · show ster (H (1, y)).1.2 - ster (H (1, y)).1.1 = _
      rw [H1]
      show ster (pf y) - ster south = a y • g y
      rw [ster_south, sub_zero]; rfl
  · intro h
    obtain ⟨H, c, cH, H0, H1⟩ := scale (fun _ => 1) a g continuous_const ca cg (fun _ => one_pos) a0 g0 g1 ga h
    have ne : ∀ z : Nonzero, south ≠ sterInv z.1 := fun z h => z.2 (by
      have := congrArg ster h
      rw [show ster (sterInv _) = _ from sterHomeo.right_inv _, ster_south] at this; exact this.symm)
    refine ⟨fun x => ⟨(south, sterInv (H x).1), ne _⟩, ⟨(south, sterInv c.1), ne _⟩, ?_, fun y => Subtype.ext (Prod.ext rfl ?_), fun y => Subtype.ext (Prod.ext rfl ?_)⟩
    · exact Continuous.subtype_mk (continuous_const.prodMk (ci.comp (continuous_subtype_val.comp cH))) _
    · show sterInv (H (0, y)).1 = _; rw [H0]
    · show sterInv (H (1, y)).1 = pf y
      rw [H1]
      show sterInv (ster (pf y)) = pf y
      exact sterHomeo.left_inv _

/-- The direction of `c₂ - p` for `c₂ = (u, 1)` and `p = (0, s)`, in the coordinates in which `c₀ - p` has the direction `e₁`: the last coordinate of `ℝ⁴` comes first. -/
noncomputable def direction (s : ℝ) (u : sphere) : Fibre := by
  have h : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := u.2
  have r0 : 0 < 1 + (1 - s) ^ 2 := by positivity
  have q : √(1 + (1 - s) ^ 2) ^ 2 = 1 + (1 - s) ^ 2 := Real.sq_sqrt r0.le
  have q0 := Real.sqrt_pos.2 r0
  have key : ((1 - s) / √(1 + (1 - s) ^ 2)) ^ 2 ≠ 1 := by
    rw [div_pow, q, ne_eq, div_eq_one_iff_eq r0.ne']; intro e; linarith
  exact ⟨![(1 - s) / √(1 + (1 - s) ^ 2), u.1 0 / √(1 + (1 - s) ^ 2), u.1 1 / √(1 + (1 - s) ^ 2), u.1 2 / √(1 + (1 - s) ^ 2)], by
    rw [sq4]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, q]; field_simp; linear_combination h,
    fun e => key (by rw [show (1 - s) / √(1 + (1 - s) ^ 2) = 1 from e]; norm_num), fun e => key (by rw [show (1 - s) / √(1 + (1 - s) ^ 2) = -1 from e]; norm_num)⟩

/-- **Example 8.4, the end of the argument.** For each point `p = (0, s)` on the open segment between `c₀ = (0, 4)` and `c₁ = (0, 0)` condition (a) of Step 8.c fails: the pair of the directions of `c₁ - p`, constantly `-e₁`, and of `c₂ - p` is not homotopic to
one constant over the sphere. -/
theorem three_points_not_null {s : ℝ} (_ : 0 < s) (_ : s < 4) :
    ¬ JoinedToConstant (fun u : sphere => (⟨(south, ⟨(direction s u).1, (direction s u).2.1, (direction s u).2.2.1⟩),
      fun h => (direction s u).2.2.2 (by rw [← show south.1 0 = (direction s u).1 0 from congrFun (congrArg Subtype.val h) 0]; rfl)⟩ : TwoPoints)) := by
  have c : Continuous (direction s) := by
    have cu : ∀ i, Continuous fun u : sphere => u.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    exacts [continuous_const, (cu 0).div_const _, (cu 1).div_const _, (cu 2).div_const _]
  rw [second_point_null c]
  rintro ⟨H, k, cH, H0, H1⟩
  have r0 : 0 < √(1 + (1 - s) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have c2 : Continuous fun x => (H x).1 := continuous_subtype_val.comp cH
  refine sphere_id_not ⟨fun x => √(1 + (1 - s) ^ 2) • (H x).1, √(1 + (1 - s) ^ 2) • k.1, (continuous_const_smul _).comp c2, fun x => smul_ne_zero r0.ne' (H x).2, fun u => by simp only [H0], fun u => ?_⟩
  simp only [H1]
  funext i
  fin_cases i <;> simp [along, direction] <;> field_simp

end MarkedFacets.Remarks
