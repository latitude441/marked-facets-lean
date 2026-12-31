/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.FormSentences

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) The form ℓ_j of a system is unique up to a positive factor, because the vectors of F_j span a hyperplane (`position_forms_unique`, by `sumForm_eq`).
(2) `ratio_invariant`. A linear bijection carries forms to forms. In ℓ_j(a)ℓ_k(b)/(ℓ_j(b)ℓ_k(a)) the factors of the two forms and of the two vectors occur once above and once below.
(3) `ratio_bound`. With the forms ∑_c δ_c(z) δ_c of FormSentences.lean the number is a continuous function of the system, and it is positive. On a compact set it has a minimum.
(4) `interval_reason`. At the vertices of F_1 the form ℓ_2 is 2c² - 1 ± c/5 and ℓ_0 is 4 (`ray_values`). c_0 = (1 + √201)/20 is the root of 10c² - c - 5 between 3/4 and 4/5, and 2c_0² - 1 - c_0/5 = 0. For c > c_0 the
number is (2c² - 1 - c/5)/(2c² - 1 + c/5) ≤ 13(c - c_0), so it tends to 0.

=== FIDELITY
Printed: "An example of a family that is not bounded is the family $F_0,F_1,F_2(u)$ of \eqref{eq:ex2} with $u=(c,0,0)$ over the interval on which $10c^2-c-5>0$ and $0<c<2$. Here $\ell_2=t-2\langle u,x\rangle+2|u|^2-1$ is
the form that vanishes on $F_2(u)$. At the vertices of $F_1$ it is $2c^2-1\pm\frac c5$. So the condition $10c^2-c-5>0$ says that $\ell_2$ is positive on $F_1$, and at the left end of the interval the hyperplane of $F_2(u)$ reaches an edge of $F_1$. For a vertex $a$ on this edge and a vertex
$b$ off it the number $\ell_2(a)\ell_0(b)/(\ell_2(b)\ell_0(a))$ tends to $0$. It does not change under linear bijections and positive factors, and on a compact set of systems it has a positive lower bound."
Printed: "The form $\ell_j$ is unique up to a positive factor."
Lean: `interval_reason`: c_0 is the left end of the interval; at c_0 the form ℓ_2 is 0 at two vertices of the tetrahedron F_1 (so on an edge) and positive at the other two; and for each δ > 0 the number for a = the first
vertex and b = the third vertex of F_1 is in (0, δ) for all c of the interval near c_0, for each choice of the forms. `ray_values`: the four values 2c² - 1 ± c/5. `ratio_invariant` and `ratio_bound`: the last sentence,
for all systems.
The vertex a is the vertex 0 of F_1 and b is the vertex 2. That the family is not bounded is `interval_not_bounded` in Definitions.lean.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `position_forms_unique` SAME. `ray_values` SAME; that ℓ_2 vanishes on F_2(u) is
not in it, it is `second_form` in IntervalAllPairs.lean. `ratio_invariant` STRONGER: for all indices, and the second family need not be a system. `ratio_bound` STRONGER: for all indices. `interval_reason` WEAKER: the limit only
for the vertices a = 0 and b = 2; missing are the other three pairs and that position forms exist for these c. Both are in `interval_reason_all_pairs` of IntervalAllPairs.lean.
-/

open Module Matrix

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution MarkedFacets.Examples MarkedFacets.Definitions

section
variable {J : Type} {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- The forms of a system are unique up to positive factors. -/
theorem position_forms_unique {F : ∀ j, V j → Fin 5 → ℝ} (hF : IsSystem L F) {l l' : J → Fin 5 → ℝ} (h : ArePositionForms F l) (h' : ArePositionForms F l') {i j : J} (ij : i ≠ j) (v : V i) : ∃ t : ℝ, 0 < t ∧ l' j = t • l j := by
  obtain ⟨t, t0, e⟩ := sumForm_eq (hF.1 j).rank (h.1 j) (h.2 j i ij.symm v)
  obtain ⟨t', t0', e'⟩ := sumForm_eq (hF.1 j).rank (h'.1 j) (h'.2 j i ij.symm v)
  refine ⟨t'⁻¹ * t, by positivity, ?_⟩
  rw [mul_smul, ← e, e', smul_smul, inv_mul_cancel₀ t0'.ne', one_smul]

/-- **The number does not change.** Let one linear bijection take the vectors of a system `F` to positive multiples of the vectors of a system `F'`. For different facets `i, j, k` and vertices `a, b` of the facet `i` the number `ℓ_j(a) ℓ_k(b) / (ℓ_j(b) ℓ_k(a))` is the same for `F` and `F'`, for all choices of the forms. -/
theorem ratio_invariant {F F' : ∀ j, V j → Fin 5 → ℝ} (hF : IsSystem L F) {l l' : J → Fin 5 → ℝ} (h : ArePositionForms F l) (h' : ArePositionForms F' l') (g : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ)) (c : ∀ j, V j → ℝ) (hg : ∀ j v, 0 < c j v ∧ g (F j v) = c j v • F' j v)
    {i j k : J} (ij : i ≠ j) (ik : i ≠ k) (a b : V i) : l j ⬝ᵥ F i a * l k ⬝ᵥ F i b / (l j ⬝ᵥ F i b * l k ⬝ᵥ F i a) = l' j ⬝ᵥ F' i a * l' k ⬝ᵥ F' i b / (l' j ⬝ᵥ F' i b * l' k ⬝ᵥ F' i a) := by
  -- the forms of `F'`, carried back
  let m : J → Fin 5 → ℝ := fun j a => l' j ⬝ᵥ g (Pi.single a 1)
  have hm : ∀ j x, m j ⬝ᵥ x = l' j ⬝ᵥ g x := fun j x => by
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (Pi.single a (x a) : Fin 5 → ℝ) = x a • Pi.single a 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  have hv : ∀ j i v, m j ⬝ᵥ F i v = c i v * l' j ⬝ᵥ F' i v := fun j i v => by rw [hm, (hg i v).2, dotProduct_smul, smul_eq_mul]
  have pm : ArePositionForms F m := ⟨fun j v => by rw [hv, h'.1, mul_zero], fun i j n v => by rw [hv]; exact mul_pos (hg j v).1 (h'.2 i j n v)⟩
  obtain ⟨t, t0, et⟩ := position_forms_unique hF h pm ij a
  obtain ⟨s, s0, es⟩ := position_forms_unique hF h pm ik a
  have p1 := h.2 j i ij.symm a; have p2 := h.2 j i ij.symm b; have p3 := h.2 k i ik.symm a; have p4 := h.2 k i ik.symm b
  have q1 := h'.2 j i ij.symm a; have q2 := h'.2 j i ij.symm b; have q3 := h'.2 k i ik.symm a; have q4 := h'.2 k i ik.symm b
  have e1 := hv j i a; have e2 := hv j i b; have e3 := hv k i a; have e4 := hv k i b
  rw [et, smul_dotProduct, smul_eq_mul] at e1 e2; rw [es, smul_dotProduct, smul_eq_mul] at e3 e4
  have ca := (hg i a).1; have cb := (hg i b).1
  rw [div_eq_div_iff (mul_pos p2 p3).ne' (mul_pos q2 q3).ne']
  have : (t * s * c i a * c i b) * (l j ⬝ᵥ F i a * l k ⬝ᵥ F i b * (l' j ⬝ᵥ F' i b * l' k ⬝ᵥ F' i a)) = (t * s * c i a * c i b) * (l' j ⬝ᵥ F' i a * l' k ⬝ᵥ F' i b * (l j ⬝ᵥ F i b * l k ⬝ᵥ F i a)) := by
    calc _ = (t * l j ⬝ᵥ F i a) * (s * l k ⬝ᵥ F i b) * (c i b * l' j ⬝ᵥ F' i b) * (c i a * l' k ⬝ᵥ F' i a) := by ring
      _ = (c i a * l' j ⬝ᵥ F' i a) * (c i b * l' k ⬝ᵥ F' i b) * (t * l j ⬝ᵥ F i b) * (s * l k ⬝ᵥ F i a) := by rw [e1, e2, e3, e4]
      _ = _ := by ring
  exact mul_left_cancel₀ (by positivity) this

theorem dt_continuous {X : Type} [TopologicalSpace X] {w : X → Fin 4 → Fin 5 → ℝ} {x : X → Fin 5 → ℝ} (hw : Continuous w) (hx : Continuous x) : Continuous fun p => dt (w p) (x p) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (continuous_apply j).comp hx
  · exact (continuous_apply j).comp ((continuous_apply i).comp hw)

/-- **The lower bound.** On a compact set of systems the number has a positive lower bound. -/
theorem ratio_bound {K : Set (∀ j, V j → Fin 5 → ℝ)} (hK : IsCompact K) (sK : ∀ F ∈ K, IsSystem L F) {i j k : J} (ij : i ≠ j) (ik : i ≠ k) (a b : V i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F ∈ K, ∀ l, ArePositionForms F l → δ ≤ l j ⬝ᵥ F i a * l k ⬝ᵥ F i b / (l j ⬝ᵥ F i b * l k ⬝ᵥ F i a) := by
  let m : J → (∀ j, V j → Fin 5 → ℝ) → Fin 5 → ℝ := fun j F => sumForm (F j) (F i a)
  let R : (∀ j, V j → Fin 5 → ℝ) → ℝ := fun F => m j F ⬝ᵥ F i a * m k F ⬝ᵥ F i b / (m j F ⬝ᵥ F i b * m k F ⬝ᵥ F i a)
  have ev : ∀ (j : J) (v : V j), Continuous fun F : (∀ j, V j → Fin 5 → ℝ) => F j v := fun j v => (continuous_apply v).comp (continuous_apply j)
  have mc : ∀ j, Continuous (m j) := fun j => continuous_pi fun a' => continuous_finsetSum _ fun c _ =>
    (dt_continuous (continuous_pi fun n => ev j (c n)) continuous_const).mul (dt_continuous (continuous_pi fun n => ev j (c n)) (ev i a))
  have dc : ∀ j v, Continuous fun F => m j F ⬝ᵥ F i v := fun j v => (mc j).dotProduct (ev i v)
  have fact : ∀ F ∈ K, ∀ l, ArePositionForms F l → (0 < m j F ⬝ᵥ F i b * m k F ⬝ᵥ F i a) ∧ 0 < R F ∧ R F = l j ⬝ᵥ F i a * l k ⬝ᵥ F i b / (l j ⬝ᵥ F i b * l k ⬝ᵥ F i a) := fun F hF l hl => by
    obtain ⟨t, t0, et⟩ := sumForm_eq ((sK F hF).1 j).rank (hl.1 j) (hl.2 j i ij.symm a)
    obtain ⟨s, s0, es⟩ := sumForm_eq ((sK F hF).1 k).rank (hl.1 k) (hl.2 k i ik.symm a)
    have p1 := hl.2 j i ij.symm a; have p2 := hl.2 j i ij.symm b; have p3 := hl.2 k i ik.symm a; have p4 := hl.2 k i ik.symm b
    have e1 : ∀ v, m j F ⬝ᵥ F i v = t * l j ⬝ᵥ F i v := fun v => by simp only [m]; rw [et, smul_dotProduct, smul_eq_mul]
    have e2 : ∀ v, m k F ⬝ᵥ F i v = s * l k ⬝ᵥ F i v := fun v => by simp only [m]; rw [es, smul_dotProduct, smul_eq_mul]
    simp only [R, e1, e2]
    refine ⟨by positivity, by positivity, ?_⟩
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rcases K.eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, fun F hF => by rw [e] at hF; exact absurd hF (Set.notMem_empty _)⟩
  have Rc : ContinuousOn R K := ((dc j a).mul (dc k b)).continuousOn.div ((dc j b).mul (dc k a)).continuousOn fun F hF => by
    obtain ⟨l, hl⟩ := (sK F hF).2; exact (fact F hF l hl).1.ne'
  obtain ⟨F0, hF0, mn⟩ := hK.exists_isMinOn ne Rc
  obtain ⟨l0, hl0⟩ := (sK F0 hF0).2
  exact ⟨R F0, (fact F0 hF0 l0 hl0).2.1, fun F hF l hl => (mn hF).trans (fact F hF l hl).2.2.le⟩
end

/-! ## The family over the interval -/

/-- The forms `ℓ₀ = 4 - t`, `ℓ₁ = t`, `ℓ₂ = t - 2⟨u, x⟩ + 2|u|² - 1` for `u = (c, 0, 0)`. -/
def rayForms (c : ℝ) : Fin 3 → Fin 5 → ℝ := ![![4, 0, 0, 0, -1], ![0, 0, 0, 0, 1], ![2 * c ^ 2 - 1, -2 * c, 0, 0, 1]]

/-- The values of the forms at the vertices of `F₁`: `ℓ₂` is `2c² - 1 - c/5` at the first two vertices and `2c² - 1 + c/5` at the other two, and `ℓ₀` is `4`. -/
theorem ray_values (c : ℝ) : (∀ v, rayForms c 0 ⬝ᵥ three ![c, 0, 0] 1 v = 4) ∧ ∀ v, rayForms c 2 ⬝ᵥ three ![c, 0, 0] 1 v = (![2 * c ^ 2 - 1 - c / 5, 2 * c ^ 2 - 1 - c / 5, 2 * c ^ 2 - 1 + c / 5, 2 * c ^ 2 - 1 + c / 5] : Fin 4 → ℝ) v := by
  constructor <;> intro v <;> fin_cases v <;> simp [rayForms, three, threePoints, hom, q, dotProduct, Fin.sum_univ_five] <;> ring

theorem ray_forms {c : ℝ} (h : 0 < 10 * c ^ 2 - c - 5 ∧ 0 < c ∧ c < 2) : ArePositionForms (three ![c, 0, 0]) (rayForms c) := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · intro j v; fin_cases j <;> fin_cases v <;> simp [rayForms, three, threePoints, hom, q, uq, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three] <;> ring
  · intro i j n v
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl n | (fin_cases v <;> simp [rayForms, three, threePoints, hom, q, uq, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three] <;> nlinarith)

/-- **The printed reason for the family that is not bounded.** Let `c₀ = (1 + √201)/20` be the left end of the interval `10c² - c - 5 > 0`, `0 < c < 2`. (1) At `c₀` the form `ℓ₂` is `0` at two vertices of `F₁`, an edge, and positive at the other two. (2) For the vertex `a = 0` on this edge and the vertex `b = 2` off it the number
`ℓ₂(a) ℓ₀(b) / (ℓ₂(b) ℓ₀(a))`, for any choice of the forms, tends to `0` if `c` tends to `c₀` in the interval. -/
theorem interval_reason : let c₀ : ℝ := (1 + √201) / 20
    (0 < c₀ ∧ c₀ < 2 ∧ ∀ c, 0 < c → c < 2 → (0 < 10 * c ^ 2 - c - 5 ↔ c₀ < c)) ∧
    (rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 0 = 0 ∧ rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 1 = 0 ∧ 0 < rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 2 ∧ 0 < rayForms c₀ 2 ⬝ᵥ three ![c₀, 0, 0] 1 3) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c₁, c₀ < c₁ ∧ ∀ c, c₀ < c → c < c₁ → c ∈ {c : ℝ | (fun _ : Fin 1 => c) ∈ interval} ∧ ∀ l, ArePositionForms (three ![c, 0, 0]) l →
      0 < l 2 ⬝ᵥ three ![c, 0, 0] 1 0 * l 0 ⬝ᵥ three ![c, 0, 0] 1 2 / (l 2 ⬝ᵥ three ![c, 0, 0] 1 2 * l 0 ⬝ᵥ three ![c, 0, 0] 1 0) ∧
      l 2 ⬝ᵥ three ![c, 0, 0] 1 0 * l 0 ⬝ᵥ three ![c, 0, 0] 1 2 / (l 2 ⬝ᵥ three ![c, 0, 0] 1 2 * l 0 ⬝ᵥ three ![c, 0, 0] 1 0) < δ := by
  intro c₀
  have r2 : √201 ^ 2 = 201 := Real.sq_sqrt (by norm_num)
  have r0 : 0 ≤ √201 := Real.sqrt_nonneg _
  have r1 : 14 < √201 := by nlinarith
  have r3 : √201 < 15 := by nlinarith
  have hc : 10 * c₀ ^ 2 - c₀ - 5 = 0 := by simp only [c₀]; linear_combination r2 / 40
  have a0 : 3 / 4 ≤ c₀ := by simp only [c₀]; linarith
  have a1 : c₀ ≤ 4 / 5 := by simp only [c₀]; linarith
  have fac : ∀ c, 10 * c ^ 2 - c - 5 = (c - c₀) * (10 * (c + c₀) - 1) := fun c => by linear_combination hc
  have side : ∀ c, 0 < c → (0 < 10 * c ^ 2 - c - 5 ↔ c₀ < c) := fun c h => by
    have : 0 < 10 * (c + c₀) - 1 := by linarith
    rw [fac, mul_pos_iff_of_pos_right this, sub_pos]
  obtain ⟨-, v2⟩ := ray_values c₀
  refine ⟨⟨by linarith, by linarith, fun c h _ => side c h⟩, ⟨?_, ?_, ?_, ?_⟩, fun δ δ0 => ⟨min 1 (c₀ + δ / 100), lt_min (by linarith) (by linarith), fun c h1 h2 => ?_⟩⟩
  · rw [v2]; show 2 * c₀ ^ 2 - 1 - c₀ / 5 = 0; linarith
  · rw [v2]; show 2 * c₀ ^ 2 - 1 - c₀ / 5 = 0; linarith
  · rw [v2]; show 0 < 2 * c₀ ^ 2 - 1 + c₀ / 5; linarith
  · rw [v2]; show 0 < 2 * c₀ ^ 2 - 1 + c₀ / 5; linarith
  have c1 : c < 1 := h2.trans_le (min_le_left _ _)
  have c2 : c - c₀ < δ / 100 := by have := h2.trans_le (min_le_right _ _); linarith
  have cm : 0 < 10 * c ^ 2 - c - 5 ∧ 0 < c ∧ c < 2 := ⟨(side c (by linarith)).2 h1, by linarith, by linarith⟩
  refine ⟨cm, fun l hl => ?_⟩
  have rF := ray_forms cm
  have sy : IsSystem allFaces (three ![c, 0, 0]) := (interval_not_bounded.1.2 ⟨fun _ => c, cm⟩)
  have := ratio_invariant sy hl rF (LinearEquiv.refl ℝ _) (fun _ _ => 1) (fun j v => ⟨one_pos, by simp⟩) (i := 1) (j := 2) (k := 0) (by decide) (by decide) 0 2
  rw [this]
  obtain ⟨w0, w2⟩ := ray_values c
  rw [w0, w0, w2, w2]
  show 0 < (2 * c ^ 2 - 1 - c / 5) * 4 / ((2 * c ^ 2 - 1 + c / 5) * 4) ∧ (2 * c ^ 2 - 1 - c / 5) * 4 / ((2 * c ^ 2 - 1 + c / 5) * 4) < δ
  have n1 : 0 < 2 * c ^ 2 - 1 - c / 5 := by linarith [cm.1]
  have n2 : 3 / 10 ≤ 2 * c ^ 2 - 1 + c / 5 := by linarith [cm.1]
  refine ⟨by positivity, ?_⟩
  rw [mul_div_mul_right _ _ (by norm_num : (4 : ℝ) ≠ 0), div_lt_iff₀ (by linarith)]
  have f := fac c
  have : 10 * c ^ 2 - c - 5 ≤ (c - c₀) * 19 := by rw [f]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left n2 δ0.le]

end MarkedFacets.Remarks
