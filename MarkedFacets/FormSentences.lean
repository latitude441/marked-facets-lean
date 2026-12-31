/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.IntroSentences
public import MarkedFacets.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `fixed_list_fails`. Take the pyramid over an octahedron, with the vertices e_0, ±e_1, e_2, -e_2 + s e_3, ±e_3. For 0 ≤ s < 1 its faces are the same (`oct_faces`). The four vertices ±e_1, e_2, -e_2 + s e_3 of the
octahedron are in one plane for s = 0 and affinely independent for s = 1/2.
(2) `regular_position_forms`. For four vectors g_c of the facet F_j let δ_c(x) be the 5 × 5 determinant with the rows x, g_(c 0), ..., g_(c 3). δ_c is linear and is 0 on the span of F_j, so it is t_c ℓ_j. Let z be a
vector of another facet. The form ∑_c δ_c(z) δ_c is (∑ t_c²) ℓ_j(z) ℓ_j, and the factor is positive because one choice c spans (`sumForm_eq`). Its coefficients are polynomials in the coordinates of the vectors, so they
are regular in y.
(3) `projection_keeps_directions`. ℓ_0 = t and ℓ_1 = 1 - t are both 0 exactly on the vectors (0, x, 0), the directions of ℝ³. A projection is the identity on its image.

=== FIDELITY
Printed: "The form $\ell_j$ is unique up to a positive factor. If the $F_j$ are regular families, the $\ell_j$ can be chosen regular in $y$, as in Step~\ref{st:ng}."
Printed: "An arbitrary fixed list $c$ is not enough: $D$ chosen vertices of a facet can be affinely independent in one realization and dependent in another one."
Printed: "The hyperplanes are parallel, so in $E$ the space $V_0\cap V_1$ is the space of directions of $\R^3$, and the projection does not change directions in $\R^3$."
Lean: `fixed_list_fails`: there are two realizations w, w' of one 4-polytope, a facet g and D = 4 different vertices c of g that are affinely independent in w and dependent in w'.
`regular_position_forms`: for each regular family of systems with at least two facets, on any set S, there are position forms ℓ_j whose five coefficients are regular functions of y (one quotient of polynomials with
rational coefficients on S). That the form is unique up to a positive factor is `position_forms_unique` in IntervalReason.lean.
`projection_keeps_directions`: V_0 ∩ V_1 is the space of the vectors (0, x, 0), and each linear projection onto it leaves each of these vectors fixed. The projection of the paper is one of them.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `fixed_list_fails` SAME. `regular_position_forms` STRONGER: for any set S,
not only a basic one, and any number of at least two facets. `projection_keeps_directions` STRONGER: for each projection onto V_0 ∩ V_1, not only the one of the paper.
-/

open Module Matrix

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples

/-! ## Section 2, end: one fixed list is not enough -/

/-- The octahedron with the vertices `±e₁, e₂, (0, -1, s), ±e₃` in the hyperplane `x₀ = 0` of `ℝ⁴`, and the apex `e₀`. The names are `none` for the apex and `some (i, 0)`, `some (i, 1)` for the opposite vertices `i`. -/
def octPyramid (s : ℝ) : Option (Fin 3 × Fin 2) → Fin 4 → ℝ
  | none => ![1, 0, 0, 0]
  | some (0, 0) => ![0, 1, 0, 0]
  | some (0, 1) => ![0, -1, 0, 0]
  | some (1, 0) => ![0, 0, 1, 0]
  | some (1, 1) => ![0, 0, -1, s]
  | some (2, 0) => ![0, 0, 0, 1]
  | some (2, 1) => ![0, 0, 0, -1]

theorem oct_value (s b : ℝ) (a : Fin 4 → ℝ) : b + ∑ k, a k * octPyramid s none k = b + a 0 ∧ b + ∑ k, a k * octPyramid s (some (0, 0)) k = b + a 1 ∧ b + ∑ k, a k * octPyramid s (some (0, 1)) k = b - a 1 ∧
    b + ∑ k, a k * octPyramid s (some (1, 0)) k = b + a 2 ∧ b + ∑ k, a k * octPyramid s (some (1, 1)) k = b - a 2 + s * a 3 ∧ b + ∑ k, a k * octPyramid s (some (2, 0)) k = b + a 3 ∧ b + ∑ k, a k * octPyramid s (some (2, 1)) k = b - a 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [octPyramid, Fin.sum_univ_four] <;> ring

/-- The faces do not depend on `s`: a set is a face if it contains no two opposite vertices or all vertices of the octahedron. -/
theorem oct_faces {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) (Z : Set (Option (Fin 3 × Fin 2))) : IsFace (octPyramid s) Z ↔ (∀ i, ¬ (some (i, 0) ∈ Z ∧ some (i, 1) ∈ Z)) ∨ ∀ v, some v ∈ Z := by
  constructor
  · rintro ⟨b, a, h, rfl⟩
    obtain ⟨-, v1, v2, v3, v4, v5, v6⟩ := oct_value s b a
    have h1 := h (some (0, 0)); have h2 := h (some (0, 1)); have h3 := h (some (1, 0)); have h4 := h (some (1, 1)); have h5 := h (some (2, 0)); have h6 := h (some (2, 1))
    by_contra q; push Not at q
    obtain ⟨⟨i, q0, q1⟩, ⟨j, k⟩, q2⟩ := q
    apply q2
    simp only [Set.mem_ofPred_eq] at q0 q1 ⊢
    rw [v1] at h1; rw [v2] at h2; rw [v3] at h3; rw [v4] at h4; rw [v5] at h5; rw [v6] at h6
    -- the value `b` at the centre is `0`
    have b0 : b = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := by
      have m1 : 0 ≤ s * (b + a 3) := mul_nonneg s0 h5
      have m2 : 0 ≤ s * (b - a 3) := mul_nonneg s0 h6
      have K : b = 0 := by
        fin_cases i
        · simp only [Fin.zero_eta] at q0 q1; rw [v1] at q0; rw [v2] at q1; linarith
        · simp only [Fin.mk_one] at q0 q1; rw [v3] at q0; rw [v4] at q1
          have : (2 - s) * b + s * (b + a 3) = 0 := by linear_combination q0 + q1
          have bb : 0 ≤ b := by linarith
          have : 0 ≤ (2 - s) * b := mul_nonneg (by linarith) bb
          have z : (2 - s) * b = 0 := by linarith
          exact (mul_eq_zero.1 z).resolve_left (by linarith)
        · simp only [Fin.reduceFinMk] at q0 q1; rw [v5] at q0; rw [v6] at q1; linarith
      subst K
      have a3 : a 3 = 0 := by linarith
      rw [a3] at h4
      exact ⟨rfl, by linarith, by linarith, a3⟩
    obtain ⟨b0, a1, a2, a3⟩ := b0
    fin_cases j <;> fin_cases k
    · exact v1.trans (by rw [b0, a1]; ring)
    · exact v2.trans (by rw [b0, a1]; ring)
    · exact v3.trans (by rw [b0, a2]; ring)
    · exact v4.trans (by rw [b0, a2, a3]; ring)
    · exact v5.trans (by rw [b0, a3]; ring)
    · exact v6.trans (by rw [b0, a3]; ring)
  · classical
    -- the value of the function at the apex
    have fin : ∀ (b : ℝ) (a : Fin 4 → ℝ), (∀ v, v ∈ Z → b + ∑ k, a k * octPyramid s v k = 0) → (∀ v, v ∉ Z → 0 < b + ∑ k, a k * octPyramid s v k) → IsFace (octPyramid s) Z := fun b a h h' => by
      refine ⟨b, a, fun v => ?_, Set.ext fun v => ⟨h v, fun q => by_contra fun n => (h' v n).ne' q⟩⟩
      by_cases q : v ∈ Z
      exacts [(h v q).ge, (h' v q).le]
    rintro (h | h)
    · let c : Fin 3 → ℝ := fun i => if some (i, 0) ∈ Z then -1 else if some (i, 1) ∈ Z then 1 else 0
      have c1 : ∀ i, some (i, 0) ∈ Z → c i = -1 := fun i q => by simp [c, q]
      have c2 : ∀ i, some (i, 1) ∈ Z → c i = 1 := fun i q => by have q0 : some (i, 0) ∉ Z := fun q' => h i ⟨q', q⟩; simp only [c]; rw [ite_eq_right q0, ite_eq_left q]
      have c3 : ∀ i, some (i, 0) ∉ Z → 0 ≤ c i := fun i q => by simp only [c, q, ite_false]; split_ifs <;> norm_num
      have c4 : ∀ i, some (i, 1) ∉ Z → c i ≤ 0 := fun i q => by simp only [c, q, ite_false]; split_ifs <;> norm_num
      have c5 : ∀ i, -1 ≤ c i ∧ c i ≤ 1 := fun i => by simp only [c]; split_ifs <;> norm_num
      have sc : -1 < s * c 2 := by have := (c5 2).1; nlinarith
      -- the second coordinate is moved if the vertex `(1, 1)` is in the set
      let a2 : ℝ := if some (1, 1) ∈ Z then 1 + s * c 2 else if some (1, 0) ∈ Z then -1 else 0
      obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := oct_value s 1 ![if none ∈ Z then -1 else 0, c 0, a2, c 2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at v0 v1 v2 v3 v4 v5 v6
      refine fin 1 ![if none ∈ Z then -1 else 0, c 0, a2, c 2] ?_ ?_
      · rintro (_ | ⟨j, k⟩) q
        · rw [v0, ite_eq_left q]; norm_num
        · fin_cases j <;> fin_cases k
          · exact v1.trans (by rw [c1 0 q]; norm_num)
          · exact v2.trans (by rw [c2 0 q]; norm_num)
          · have q' : some ((1 : Fin 3), (1 : Fin 2)) ∉ Z := fun q' => h 1 ⟨q, q'⟩
            exact v3.trans (by simp only [a2, q', ite_false]; rw [ite_eq_left (show some ((1 : Fin 3), (0 : Fin 2)) ∈ Z from q)]; norm_num)
          · exact v4.trans (by simp only [a2]; rw [ite_eq_left (show some ((1 : Fin 3), (1 : Fin 2)) ∈ Z from q)]; ring)
          · exact v5.trans (by rw [c1 2 q]; norm_num)
          · exact v6.trans (by rw [c2 2 q]; norm_num)
      · rintro (_ | ⟨j, k⟩) q
        · rw [v0, ite_eq_right q]; norm_num
        · fin_cases j <;> fin_cases k
          · refine v1.symm ▸ ?_; linarith [c3 0 q]
          · refine v2.symm ▸ ?_; linarith [c4 0 q]
          · refine v3.symm ▸ ?_
            simp only [a2]; rw [ite_eq_right (show some ((1 : Fin 3), (0 : Fin 2)) ∉ Z from q)]; split_ifs <;> linarith
          · refine v4.symm ▸ ?_
            simp only [a2]; rw [ite_eq_right (show some ((1 : Fin 3), (1 : Fin 2)) ∉ Z from q)]; split_ifs <;> linarith
          · refine v5.symm ▸ ?_; linarith [c3 2 q]
          · refine v6.symm ▸ ?_; linarith [c4 2 q]
    · obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := oct_value s 0 ![if none ∈ Z then 0 else 1, 0, 0, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at v0 v1 v2 v3 v4 v5 v6
      refine fin 0 ![if none ∈ Z then 0 else 1, 0, 0, 0] ?_ ?_
      · rintro (_ | ⟨j, k⟩) q
        · rw [v0, ite_eq_left q]; norm_num
        · fin_cases j <;> fin_cases k
          exacts [v1.trans (by ring), v2.trans (by ring), v3.trans (by ring), v4.trans (by ring), v5.trans (by ring), v6.trans (by ring)]
      · rintro (_ | v) q
        · rw [v0, ite_eq_right q]; norm_num
        · exact absurd (h v) q

theorem oct_polytope {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) : IsPolytope (octPyramid s) := by
  refine ⟨PT4.Face.aff_of_cert fun l => ?_, PT4.Face.ci_of_faces fun v => (oct_faces s0 s1 _).2 (.inl fun i q => ?_)⟩
  · let u : Option (Fin 3 × Fin 2) → Option (Fin 3 × Fin 2) → ℝ := fun v => Pi.single v 1
    let m : Fin 4 → Option (Fin 3 × Fin 2) → ℝ := ![u none - (1 / 2 : ℝ) • u (some (0, 0)) - (1 / 2 : ℝ) • u (some (0, 1)), (1 / 2 : ℝ) • u (some (0, 0)) - (1 / 2 : ℝ) • u (some (0, 1)), u (some (1, 0)) - (1 / 2 : ℝ) • u (some (0, 0)) - (1 / 2 : ℝ) • u (some (0, 1)), (1 / 2 : ℝ) • u (some (2, 0)) - (1 / 2 : ℝ) • u (some (2, 1))]
    refine ⟨m l, ?_, fun k => ?_⟩
    · fin_cases l <;> simp [m, u, Finset.sum_sub_distrib, ← Finset.mul_sum] <;> norm_num
    · fin_cases l <;> fin_cases k <;> simp [m, u, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, octPyramid] <;> norm_num
  · have a := q.1; have b := q.2
    simp only [Set.mem_singleton_iff] at a b
    have := Option.some.inj (a.trans b.symm)
    exact absurd (congrArg Prod.snd this) (by simp)

/-- **Section 2, the last sentence.** There are two realizations of one `4`-polytope and `4` chosen vertices of one of its facets that are affinely independent in one realization and dependent in the other one. So the determinants `δ_c` of this list `c` are all `0` in the
second realization, and no list of vertices that is fixed in advance gives the facet form. -/
theorem fixed_list_fails : ∃ (V : Type) (_ : Fintype V) (w w' : V → Fin 4 → ℝ) (g : Set V) (c : Fin 4 → V), IsPolytope w ∧ IsPolytope w' ∧ IsCombIso w w' (Equiv.refl V) ∧ IsFacet w g ∧ IsFacet w' g ∧ Function.Injective c ∧ (∀ i, c i ∈ g) ∧
    AffineIndependent ℝ (fun i => w (c i)) ∧ ¬ AffineIndependent ℝ (fun i => w' (c i)) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have fac : ∀ {s : ℝ}, 0 ≤ s → s < 1 → IsFacet (octPyramid s) {v | v ≠ none} := fun {s} s0 s1 => by
    refine ⟨(oct_faces s0 s1 _).2 (.inr fun v => by simp), fun q => ?_, fun Z' hZ sub => ?_⟩
    · have : (none : Option (Fin 3 × Fin 2)) ∈ {v : Option (Fin 3 × Fin 2) | v ≠ none} := q ▸ Set.mem_univ _
      exact this rfl
    · by_cases q : none ∈ Z'
      · right; exact Set.eq_univ_of_forall fun v => by rcases v with _ | v; exacts [q, sub (by simp)]
      · left; ext v; exact ⟨fun h e => q (e ▸ h), fun h => sub h⟩
  refine ⟨_, inferInstance, octPyramid (1 / 2), octPyramid 0, {v | v ≠ none}, ![some (0, 0), some (0, 1), some (1, 0), some (1, 1)], oct_polytope h0 h1, oct_polytope le_rfl one_pos, fun Z => ?_, fac h0 h1, fac le_rfl one_pos, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.coe_refl, Set.image_id, oct_faces h0 h1, oct_faces le_rfl one_pos]
  · decide
  · decide
  · rw [affineIndependent_iff]
    intro t g g0 g1 i hi
    -- extend the coefficients by `0`
    let G : Fin 4 → ℝ := fun i => if i ∈ t then g i else 0
    have G0 : ∑ i, G i = 0 := by simpa [G, Finset.sum_ite_mem] using g0
    have G1 : ∀ k, ∑ i, G i * octPyramid (1 / 2) (![some (0, 0), some (0, 1), some (1, 0), some (1, 1)] i) k = 0 := fun k => by
      have := congrFun g1 k
      simpa [G, Finset.sum_ite_mem, ite_mul] using this
    have e1 := G1 1; have e2 := G1 2; have e3 := G1 3
    simp [Fin.sum_univ_four, octPyramid] at e1 e2 e3 G0
    have Gi : G i = 0 := by fin_cases i <;> simp <;> linarith
    simpa [G, hi] using Gi
  · rw [affineIndependent_iff]
    push Not
    refine ⟨Finset.univ, ![1, 1, -1, -1], ?_, ?_, 0, Finset.mem_univ _, ?_⟩
    · simp [Fin.sum_univ_four]
    · funext k; fin_cases k <;> simp [Fin.sum_univ_four, octPyramid]
    · simp

/-! ## Section 8.1: the forms can be chosen regular -/

section regular
variable {ν : Type} {S : Set (ν → ℝ)}

theorem regOn_const (q : ℚ) : IsRegularOn S fun _ => (q : ℝ) := ⟨MvPolynomial.C q, 1, fun y => by simp⟩

theorem regOn_add {f g : S → ℝ} (hf : IsRegularOn S f) (hg : IsRegularOn S g) : IsRegularOn S fun y => f y + g y := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * q' + p' * q, q * q', fun y => ⟨by rw [map_mul]; exact mul_ne_zero (h y).1 (h' y).1, ?_⟩⟩
  show f y + g y = _
  rw [(h y).2, (h' y).2, div_add_div _ _ (h y).1 (h' y).1]; simp only [map_add, map_mul]; ring

theorem regOn_mul {f g : S → ℝ} (hf : IsRegularOn S f) (hg : IsRegularOn S g) : IsRegularOn S fun y => f y * g y := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * p', q * q', fun y => ⟨by rw [map_mul]; exact mul_ne_zero (h y).1 (h' y).1, ?_⟩⟩
  show f y * g y = _
  rw [(h y).2, (h' y).2, div_mul_div_comm]; simp only [map_mul]

theorem regOn_sum {ι : Type} (s : Finset ι) {f : ι → S → ℝ} (h : ∀ i, IsRegularOn S (f i)) : IsRegularOn S fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regOn_const (S := S) 0
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact regOn_add (h a) ih

theorem regOn_prod {ι : Type} (s : Finset ι) {f : ι → S → ℝ} (h : ∀ i, IsRegularOn S (f i)) : IsRegularOn S fun y => ∏ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regOn_const (S := S) 1
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact regOn_mul (h a) ih

theorem regOn_det {n : ℕ} {M : S → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, IsRegularOn S fun y => M y i j) : IsRegularOn S fun y => (M y).det := by
  simp only [Matrix.det_apply']
  refine regOn_sum _ fun σ => regOn_mul ?_ (regOn_prod _ fun i => h _ _)
  exact_mod_cast regOn_const (S := S) (Equiv.Perm.sign σ : ℤ)
end regular

/-- The determinant of the vector `x` and four vectors. -/
noncomputable def dt (w : Fin 4 → Fin 5 → ℝ) (x : Fin 5 → ℝ) : ℝ := (Matrix.of (vecCons x w)).det

theorem dt_linear (w : Fin 4 → Fin 5 → ℝ) : ∃ f : (Fin 5 → ℝ) →ₗ[ℝ] ℝ, ∀ x, f x = dt w x := by
  have e : ∀ x, Matrix.of (vecCons x w) = (Matrix.of (vecCons (0 : Fin 5 → ℝ) w)).updateRow 0 x := fun x => by
    ext i j; refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply]
  exact ⟨{ toFun := dt w
           map_add' := fun x y => by unfold dt; rw [e, e x, e y, Matrix.det_updateRow_add]
           map_smul' := fun r x => by unfold dt; rw [e, e x, Matrix.det_updateRow_smul]; rfl }, fun _ => rfl⟩

/-- The form of the facet `g` that is positive at `z`: the sum of the products `δ_c(x) δ_c(z)` over all lists `c` of four vertices of the facet. -/
noncomputable def sumForm {V : Type} [Fintype V] (g : V → Fin 5 → ℝ) (z : Fin 5 → ℝ) : Fin 5 → ℝ := fun a => ∑ c : Fin 4 → V, dt (fun k => g (c k)) (Pi.single a 1) * dt (fun k => g (c k)) z

/-- The form `sumForm` is a positive multiple of each form that is `0` on the facet and positive at `z`. -/
theorem sumForm_eq {V : Type} [Fintype V] {g : V → Fin 5 → ℝ} (r : finrank ℝ (Submodule.span ℝ (Set.range g)) = 4) {l z : Fin 5 → ℝ} (h0 : ∀ v, l ⬝ᵥ g v = 0) (hz : 0 < l ⬝ᵥ z) : ∃ t : ℝ, 0 < t ∧ sumForm g z = t • l := by
  let lf : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := { toFun := fun x => l ⬝ᵥ x, map_add' := dotProduct_add l, map_smul' := fun r x => by simp [dotProduct_smul] }
  have hz' : lf z ≠ 0 := hz.ne'
  -- the span of the facet is the hyperplane `l = 0`
  have sp : Submodule.span ℝ (Set.range g) = LinearMap.ker lf := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro _ ⟨v, rfl⟩; exact h0 v)) ?_
    have rk := lf.finrank_range_add_finrank_ker
    have : LinearMap.range lf = ⊤ := LinearMap.range_eq_top.2 fun t => ⟨(t / lf z) • z, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz']⟩
    rw [this, finrank_top] at rk
    simp at rk; omega
  -- each determinant is a multiple of `l`
  have mul : ∀ (c : Fin 4 → V) (x : Fin 5 → ℝ), dt (fun k => g (c k)) x = lf x / lf z * dt (fun k => g (c k)) z := fun c x => by
    obtain ⟨f, hf⟩ := dt_linear fun k => g (c k)
    have van : ∀ v, f (g v) = 0 := fun v => by
      rw [hf]; by_contra q
      have li := Matrix.linearIndependent_rows_of_det_ne_zero q
      have le : Submodule.span ℝ (Set.range (Matrix.of (vecCons (g v) fun k => g (c k))).row) ≤ Submodule.span ℝ (Set.range g) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨i, rfl⟩
        refine Fin.cases ⟨v, rfl⟩ (fun i => ⟨c i, rfl⟩) i
      have := Submodule.finrank_mono le
      have li' : LinearIndependent ℝ (Matrix.of (vecCons (g v) fun k => g (c k))).row := li
      rw [finrank_span_eq_card li', r] at this
      simp at this
    have kr : LinearMap.ker lf ≤ LinearMap.ker f := by rw [← sp, Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact van v
    have := kr (show x - (lf x / lf z) • z ∈ LinearMap.ker lf by rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz', sub_self])
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [← hf, ← hf, this]
  -- one of them is not `0`
  obtain ⟨c0, n0⟩ : ∃ c : Fin 4 → V, dt (fun k => g (c k)) z ≠ 0 := by
    obtain ⟨f, f1, f2, f3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range g)
    choose c hc using f1
    refine ⟨fun k => c (Fin.cast r.symm k), ?_⟩
    have li : LinearIndependent ℝ (vecCons z fun k => g (c (Fin.cast r.symm k))) := by
      refine linearIndependent_finCons.2 ⟨?_, fun q => ?_⟩
      · simp only [hc]; exact f3.comp _ (Fin.cast_injective _)
      · have : z ∈ Submodule.span ℝ (Set.range g) := Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩) q
        rw [sp] at this; exact hz' this
    have := (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (vecCons z fun k => g (c (Fin.cast r.symm k))))).1 li
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  refine ⟨(∑ c : Fin 4 → V, dt (fun k => g (c k)) z ^ 2) / lf z, div_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨c0, Finset.mem_univ _, by positivity⟩) hz, funext fun a => ?_⟩
  have la : lf (Pi.single a 1) = l a := by show l ⬝ᵥ Pi.single a 1 = _; simp
  simp only [sumForm, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul c (Pi.single a 1), la]; ring

/-- **Section 8.1: for a regular family of systems the forms `ℓ_j` can be chosen regular in `y`.** -/
theorem regular_position_forms {ν J : Type} {S : Set (ν → ℝ)} (J2 : ∀ j : J, ∃ i, i ≠ j) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ} (hF : IsRegularFamily L F) :
    ∃ l : J → S → Fin 5 → ℝ, (∀ j a, IsRegularOn S fun y => l j y a) ∧ ∀ y, ArePositionForms (F y) fun j => l j y := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨y0⟩⟩
  · exact ⟨fun _ _ => 0, fun _ _ => by simpa using regOn_const (S := S) 0, fun y => isEmptyElim y⟩
  have ne : ∀ j, Nonempty (V j) := fun j => by
    by_contra q; rw [not_nonempty_iff] at q
    have := ((hF.2 y0).1 j).rank
    rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot] at this; omega
  choose i hi using J2
  let v0 : ∀ j, V (i j) := fun j => (ne (i j)).some
  have K : ∀ y j, ∃ t : ℝ, 0 < t ∧ ∃ l, ArePositionForms (F y) l ∧ sumForm (F y j) (F y (i j) (v0 j)) = t • l j := fun y j => by
    obtain ⟨l, hl⟩ := (hF.2 y).2
    obtain ⟨t, t0, e⟩ := sumForm_eq ((hF.2 y).1 j).rank (hl.1 j) (hl.2 j (i j) (hi j).symm (v0 j))
    exact ⟨t, t0, l, hl, e⟩
  refine ⟨fun j y => sumForm (F y j) (F y (i j) (v0 j)), fun j a => ?_, fun y => ⟨fun j v => ?_, fun j j' n v => ?_⟩⟩
  · have D : ∀ (c : Fin 4 → V j) (x : S → Fin 5 → ℝ), (∀ b, IsRegularOn S fun y => x y b) → IsRegularOn S fun y => dt (fun k => F y j (c k)) (x y) := fun c x hx =>
      regOn_det fun k b => by
        refine Fin.cases ?_ (fun k => ?_) k
        · exact hx b
        · exact hF.1 j (c k) b
    refine regOn_sum _ fun c => regOn_mul (D c (fun _ => Pi.single a 1) fun b => ?_) (D c _ fun b => hF.1 _ _ b)
    by_cases h : b = a
    · subst h; simpa using regOn_const (S := S) 1
    · simpa [Pi.single_apply, h] using regOn_const (S := S) 0
  · obtain ⟨t, -, l, hl, e⟩ := K y j
    show sumForm _ _ ⬝ᵥ _ = 0
    rw [e, smul_dotProduct, hl.1, smul_zero]
  · obtain ⟨t, t0, l, hl, e⟩ := K y j
    show 0 < sumForm _ _ ⬝ᵥ _
    rw [e, smul_dotProduct]; exact mul_pos t0 (hl.2 _ _ n _)

/-! ## Example 8.2: the projection -/

/-- **Example 8.2.** In `E = ℝ⁵` the space `ℓ₀ = ℓ₁ = 0` is the space of the directions `(0, x, 0)` of `ℝ³`, and each linear projection of `E` onto this space does not change these directions. -/
theorem projection_keeps_directions : (∀ x : Fin 5 → ℝ, (turnForms 0 ⬝ᵥ x = 0 ∧ turnForms 1 ⬝ᵥ x = 0) ↔ ∃ d : Fin 3 → ℝ, x = ![0, d 0, d 1, d 2, 0]) ∧
    ∀ π : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ), (∀ x, turnForms 0 ⬝ᵥ π x = 0 ∧ turnForms 1 ⬝ᵥ π x = 0) → (∀ x, π (π x) = π x) → (∀ x, turnForms 0 ⬝ᵥ x = 0 ∧ turnForms 1 ⬝ᵥ x = 0 → ∃ z, π z = x) → ∀ d : Fin 3 → ℝ, π ![0, d 0, d 1, d 2, 0] = ![0, d 0, d 1, d 2, 0] := by
  have a : ∀ x : Fin 5 → ℝ, (turnForms 0 ⬝ᵥ x = 0 ∧ turnForms 1 ⬝ᵥ x = 0) ↔ ∃ d : Fin 3 → ℝ, x = ![0, d 0, d 1, d 2, 0] := fun x => by
    rw [turn_directions]
    constructor
    · rintro ⟨h0, h4⟩
      exact ⟨![x 1, x 2, x 3], funext fun k => by fin_cases k <;> simp [h0, h4]⟩
    · rintro ⟨d, rfl⟩; exact ⟨rfl, rfl⟩
  refine ⟨a, fun π _ id on d => ?_⟩
  obtain ⟨z, hz⟩ := on _ ((a _).2 ⟨d, rfl⟩)
  rw [← hz, id]

end MarkedFacets.Remarks
