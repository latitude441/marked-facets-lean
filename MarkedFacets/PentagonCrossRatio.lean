/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.RemarkUnique
public import Library.KFields.Conv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
CROSS RATIO. Four different lines through one point in one plane have directions u₀, u₁, u₂ = αu₀ + βu₁, u₃ = γu₀ + δu₁, and the cross ratio is βγ/(αδ). u₀, u₁ are linearly independent, so there is one such number (`crossRatio_unique`). In coordinates it is
D₀₂D₁₃/(D₀₃D₁₂), where D_ij is the determinant of u_i, u_j (`crossRatio_det`). It is not 0 and not 1 (`crossRatio_ne`).
PROJECTIVE MAPS KEEP IT (`crossRatio_shape`). Let φ be linear and injective with φ(1, G_i) = k_i(1, w_i), k_i > 0. Modulo (1, w₀) the vector φ(0, G_i - G₀) is k_i(0, w_i - w₀). So u₂ = αu₀ + βu₁ for G gives k₃u₂ = αk₁u₀ + βk₂u₁ for w, and in the same way
k₄u₃ = γk₁u₀ + δk₂u₁. All k_i cancel in βγ/(αδ).
THE PENTAGON. Points (x_i, x_i²) with five different x_i are the vertices of a pentagon: the function (x - x_i)² = x_i² - 2x_i x + x² is affine in (x, x²), it is 0 at the point i and positive at the others. The direction from the point 0 to the point i is a multiple of
(1, x_i + x₀), so the cross ratio of the four lines from the point 0 is (x₃ - x₁)(x₂ - x₄)/((x₂ - x₃)(x₄ - x₁)). For x₁ = 0, x₂ = 1, x₃ = q/(1 + q), x₄ = q/(c + q) this is c. Take q = 1, or q = 2 if c = -1. The four numbers are different because c ≠ 0, 1.
For x₀ take a rational number larger than all of them.
`pentagon_with_cross_ratio`. The coordinates of the pentagon are quotients of polynomials in c with rational coefficients, so they are regular on the set {c}, which is basic because c is algebraic. Theorem A(i) for the pentagon (dimension 2 < d) and S = {c} gives a d-polytope
P with one class of realizations, so P is projectively unique, and in each realization the marked face is the pentagon up to a projective map. So the cross ratio is c.
`constant_cross_ratio_algebraic`. The realizations of P are given by finitely many polynomial equations and inequalities with integer coefficients in the coordinates and some further numbers. By Tarski's theorem there is a realization with algebraic coordinates. Its cross
ratio is c, and by the formula with determinants it is a quotient of polynomials in the coordinates. So c is algebraic.

=== FIDELITY
Printed (after Corollary 1.1): "For example, a pentagon carries numbers: the four lines that join one vertex to the other four vertices have a cross ratio. Let c≠0,1 be a real algebraic number and d≥4. Corollary 1.1, applied to a repeated pyramid over a pentagon, gives
a projectively unique d-polytope with a marked pentagon for which this cross ratio, for one order of the lines, is c in every realization. Conversely, a cross ratio that is the same in all realizations of a polytope is algebraic, because by Tarski's theorem one of the
realizations has algebraic coordinates."
Lean: `pentagon_with_cross_ratio`: for d ≥ 4 and a real algebraic c ≠ 0, 1 there are a projectively unique d-polytope P, a pentagon G (a 2-polytope with five vertices) and a list e of five vertices of P such that in every realization w of P the list e is the list of the
vertices of a face that is projectively equivalent to G, and the lines from w(e 0) to w(e 1), w(e 2), w(e 3), w(e 4), in this order, have the cross ratio c.
`constant_cross_ratio_algebraic`: let P be a polytope of any dimension and e a list of five vertices such that in all realizations of P the lines from the vertex e 0 to the other four have the cross ratio c. Then c is algebraic.
Notes. (1) The names of the list e need not follow the boundary of the pentagon; the list gives "one order of the lines". (2) The proof uses Theorem A(i) for the pentagon itself, not Corollary 1.1 for a repeated pyramid. So the Lean statement does not say that the pentagon
is a face of a facet that is a repeated pyramid; the paper names this only as the way to the polytope. (3) In the converse the five vertices need not be the vertices of a pentagon. (4) `IsCrossRatio u c` contains the condition that the four lines are different and in one plane.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `pentagon_with_cross_ratio` SAME; the route of the print, Corollary 1.1 for a repeated pyramid, is not in the
statement. `constant_cross_ratio_algebraic` STRONGER: for any dimension and any five vertices; the printed reason (a realization with algebraic coordinates) is not stated. `crossRatio_det` SAME, `crossRatio_ne` SAME. `crossRatio_shape` STRONGER: for any five points in any
dimension. `crossRatio_unique` WEAKER: it gives at most one value; missing is that each pentagon has a cross ratio at each vertex. That is `pentagon_has_cross_ratio` in IntroSentences.lean.
-/

open Module

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-- `c` is the cross ratio of the four lines through one point with the directions `u 0, u 1, u 2, u 3`: the first two directions are linearly independent, the lines are in one plane, no two of the
four lines are equal, and with `u 2 = α u 0 + β u 1`, `u 3 = γ u 0 + δ u 1` the number `c` is `β γ / (α δ)`. -/
def IsCrossRatio {E : Type} [AddCommGroup E] [Module ℝ E] (u : Fin 4 → E) (c : ℝ) : Prop :=
  LinearIndependent ℝ ![u 0, u 1] ∧ ∃ α β γ δ : ℝ, u 2 = α • u 0 + β • u 1 ∧ u 3 = γ • u 0 + δ • u 1 ∧
    α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ δ ≠ 0 ∧ α * δ ≠ β * γ ∧ c = β * γ / (α * δ)

/-- the four lines that join the vertex `e 0` of the list `e` to the vertices `e 1, e 2, e 3, e 4`, in the realization `w` -/
def joins {V : Type} {d : ℕ} (w : V → Fin d → ℝ) (e : Fin 5 → V) : Fin 4 → Fin d → ℝ := fun i => w (e i.succ) - w (e 0)

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The cross ratio is one number. -/
theorem crossRatio_unique {u : Fin 4 → E} {c c' : ℝ} (h : IsCrossRatio u c) (h' : IsCrossRatio u c') : c = c' := by
  obtain ⟨li, α, β, γ, δ, h2, h3, -, -, -, -, -, hc⟩ := h
  obtain ⟨-, α', β', γ', δ', h2', h3', -, -, -, -, -, hc'⟩ := h'
  have key : ∀ a b a' b' : ℝ, a • u 0 + b • u 1 = a' • u 0 + b' • u 1 → a = a' ∧ b = b' := fun a b a' b' h => by
    have := LinearIndependent.pair_iff.1 li (a - a') (b - b') (by rw [sub_smul, sub_smul]; rw [← sub_eq_zero] at h; rw [← h]; abel)
    exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  obtain ⟨rfl, rfl⟩ := key _ _ _ _ (h2.symm.trans h2')
  obtain ⟨rfl, rfl⟩ := key _ _ _ _ (h3.symm.trans h3')
  rw [hc, hc']

/-- The formula with determinants: if `f`, `g` are two linear functions on the space, and `D i j = f (u i) g (u j) - f (u j) g (u i)`, then `c · D 0 3 · D 1 2 = D 0 2 · D 1 3`. For coordinates `f`, `g` of the plane of the
lines this is the usual cross ratio `(D 0 2 · D 1 3) / (D 0 3 · D 1 2)`. -/
theorem crossRatio_det {u : Fin 4 → E} {c : ℝ} (h : IsCrossRatio u c) (f g : E →ₗ[ℝ] ℝ) :
    c * ((f (u 0) * g (u 3) - f (u 3) * g (u 0)) * (f (u 1) * g (u 2) - f (u 2) * g (u 1))) =
      (f (u 0) * g (u 2) - f (u 2) * g (u 0)) * (f (u 1) * g (u 3) - f (u 3) * g (u 1)) := by
  obtain ⟨li, α, β, γ, δ, h2, h3, a0, b0, c0, d0, -, rfl⟩ := h
  rw [h2, h3]
  simp only [map_add, map_smul, smul_eq_mul]
  field_simp
  ring

theorem crossRatio_ne {u : Fin 4 → E} {c : ℝ} (h : IsCrossRatio u c) : c ≠ 0 ∧ c ≠ 1 := by
  obtain ⟨li, α, β, γ, δ, h2, h3, a0, b0, c0, d0, n, rfl⟩ := h
  exact ⟨div_ne_zero (mul_ne_zero b0 c0) (mul_ne_zero a0 d0), fun h => n ((div_eq_one_iff_eq (mul_ne_zero a0 d0)).1 h).symm⟩
end

/-- A projective map keeps the cross ratio of the lines that join one point of a list to the other four. -/
theorem crossRatio_shape {V : Type} {r d : ℕ} {G : Fin 5 → Fin r → ℝ} {w : V → Fin d → ℝ} {e : Fin 5 → V} {c : ℝ} (h : IsFaceWithShape G w e) (hc : IsCrossRatio (joins G id) c) : IsCrossRatio (joins w e) c := by
  obtain ⟨-, -, φ, k, inj, hk⟩ := h
  obtain ⟨li, α, β, γ, δ, h2, h3, a0, b0, c0, d0, n, rfl⟩ := hc
  have k0 := fun i => (hk i).1
  have hv : ∀ i : Fin 4, φ (0, joins G id i) = (k i.succ - k 0, k i.succ • w (e i.succ) - k 0 • w (e 0)) := fun i => by
    have : ((0, joins G id i) : ℝ × (Fin r → ℝ)) = (1, G i.succ) - (1, G 0) := by simp [joins]
    rw [this, map_sub, (hk _).2, (hk _).2]; ext <;> simp
  -- a relation of the directions goes over
  have rel : ∀ (i : Fin 4) (a b : ℝ), joins G id i = a • joins G id 0 + b • joins G id 1 → k i.succ • joins w e i = (a * k 1) • joins w e 0 + (b * k 2) • joins w e 1 := fun i a b h => by
    have q : φ (0, joins G id i) = a • φ (0, joins G id 0) + b • φ (0, joins G id 1) := by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp [h]
    rw [hv, hv, hv] at q
    have q1 := congrArg Prod.fst q
    have q2 := congrArg Prod.snd q
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at q1 q2
    funext x
    have q3 := congrFun q2 x
    simp only [joins, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at q3 ⊢
    linear_combination q3 - w (e 0) x * q1
  have r2 := rel 2 α β h2
  have r3 := rel 3 γ δ h3
  have s2 : (2 : Fin 4).succ = 3 := rfl
  have s3 : (3 : Fin 4).succ = 4 := rfl
  rw [s2] at r2; rw [s3] at r3
  have k1 := (k0 1).ne'; have k2 := (k0 2).ne'; have k3 := (k0 3).ne'; have k4 := (k0 4).ne'
  refine ⟨LinearIndependent.pair_iff.2 fun a b h => ?_, α * k 1 / k 3, β * k 2 / k 3, γ * k 1 / k 4, δ * k 2 / k 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : a • joins w e 0 + b • joins w e 1 = 0 := h
    let A := a / k 1
    let B := b / k 2
    let C := A * (k 1 - k 0) + B * (k 2 - k 0)
    have hA : A * k 1 = a := div_mul_cancel₀ _ k1
    have hB : B * k 2 = b := div_mul_cancel₀ _ k2
    have z : φ (0, A • joins G id 0 + B • joins G id 1) = φ ((C / k 0) • (1, G 0)) := by
      have : ((0, A • joins G id 0 + B • joins G id 1) : ℝ × (Fin r → ℝ)) = A • (0, joins G id 0) + B • (0, joins G id 1) := by ext <;> simp
      rw [this, map_add, map_smul, map_smul, map_smul, hv, hv, (hk 0).2, smul_smul, div_mul_cancel₀ _ (k0 0).ne']
      refine Prod.ext ?_ (funext fun x => ?_)
      · simp [C]
      · have hx := congrFun h x
        simp only [joins, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hx
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, C]
        rw [← hA, ← hB] at hx
        linear_combination hx
    have z' := inj z
    have c0' : C / k 0 = 0 := by simpa using (congrArg Prod.fst z').symm
    rw [c0', zero_smul] at z'
    have := LinearIndependent.pair_iff.1 li A B (congrArg Prod.snd z')
    exact ⟨by rw [← hA, this.1, zero_mul], by rw [← hB, this.2, zero_mul]⟩
  · rw [← smul_right_injective _ k3 |>.eq_iff]; show k 3 • _ = k 3 • _
    rw [r2, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ k3, mul_div_cancel₀ _ k3]
  · rw [← smul_right_injective _ k4 |>.eq_iff]; show k 4 • _ = k 4 • _
    rw [r3, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ k4, mul_div_cancel₀ _ k4]
  · positivity
  · positivity
  · positivity
  · positivity
  · intro h; apply n; field_simp at h; exact h
  · field_simp

/-! ## The pentagon -/

/-- The pentagon with the vertices `(x_i, x_i²)`. -/
def parabola (x : Fin 5 → ℝ) : Fin 5 → Fin 2 → ℝ := fun i => ![x i, x i ^ 2]

/-- Five points of a parabola are the vertices of a pentagon. -/
theorem parabola_polytope {x : Fin 5 → ℝ} (hx : Function.Injective x) : IsPolytope (parabola x) := by
  refine ⟨?_, PT4.Face.ci_of_faces fun i => ⟨x i ^ 2, ![-2 * x i, 1], fun j => ?_, ?_⟩⟩
  · have a : x 0 - x 1 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
    have b : x 0 - x 2 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
    have c : x 1 - x 2 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
    -- numbers with `∑ c = 0`, `∑ c x = p`, `∑ c x² = q`
    have K : ∀ p q : ℝ, ∃ m : Fin 5 → ℝ, ∑ i, m i = 0 ∧ ∑ i, m i * x i = p ∧ ∑ i, m i * x i ^ 2 = q := fun p q => by
      refine ⟨![(q - p * (x 1 + x 2)) / ((x 0 - x 1) * (x 0 - x 2)), -(q - p * (x 0 + x 2)) / ((x 0 - x 1) * (x 1 - x 2)), (q - p * (x 0 + x 1)) / ((x 0 - x 2) * (x 1 - x 2)), 0, 0], ?_, ?_, ?_⟩ <;>
        simp [Fin.sum_univ_five] <;> field_simp <;> ring
    refine PT4.Face.aff_of_cert fun l => ?_
    fin_cases l
    · obtain ⟨m, m0, m1, m2⟩ := K 1 0
      exact ⟨m, m0, fun k => by fin_cases k <;> simp [parabola, m1, m2]⟩
    · obtain ⟨m, m0, m1, m2⟩ := K 0 1
      exact ⟨m, m0, fun k => by fin_cases k <;> simp [parabola, m1, m2]⟩
  · have : x i ^ 2 + ∑ k, (![-2 * x i, 1] : Fin 2 → ℝ) k * parabola x j k = (x j - x i) ^ 2 := by simp [parabola, Fin.sum_univ_two]; ring
    rw [this]; positivity
  · ext j
    have : x i ^ 2 + ∑ k, (![-2 * x i, 1] : Fin 2 → ℝ) k * parabola x j k = (x j - x i) ^ 2 := by simp [parabola, Fin.sum_univ_two]; ring
    show j ∈ ({i} : Set _) ↔ _ = _
    rw [this, sq_eq_zero_iff, sub_eq_zero, hx.eq_iff]; rfl

/-- The cross ratio of the lines from the point `x 0` of the parabola to the other four points. -/
theorem parabola_crossRatio {x : Fin 5 → ℝ} (hx : Function.Injective x) : IsCrossRatio (joins (parabola x) id) ((x 3 - x 1) * (x 2 - x 4) / ((x 2 - x 3) * (x 4 - x 1))) := by
  have n : ∀ i j, i ≠ j → x i - x j ≠ 0 := fun i j h => sub_ne_zero.2 (hx.ne h)
  have n10 := n 1 0 (by decide); have n20 := n 2 0 (by decide); have n30 := n 3 0 (by decide); have n40 := n 4 0 (by decide)
  have n21 := n 2 1 (by decide); have n31 := n 3 1 (by decide); have n24 := n 2 4 (by decide); have n23 := n 2 3 (by decide); have n41 := n 4 1 (by decide); have n43 := n 4 3 (by decide)
  have s2 : (2 : Fin 4).succ = 3 := rfl
  have s3 : (3 : Fin 4).succ = 4 := rfl
  refine ⟨LinearIndependent.pair_iff.2 fun a b h => ?_, (x 3 - x 0) * (x 2 - x 3) / ((x 1 - x 0) * (x 2 - x 1)), (x 3 - x 0) * (x 3 - x 1) / ((x 2 - x 0) * (x 2 - x 1)),
    (x 4 - x 0) * (x 2 - x 4) / ((x 1 - x 0) * (x 2 - x 1)), (x 4 - x 0) * (x 4 - x 1) / ((x 2 - x 0) * (x 2 - x 1)), ?_, ?_, by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [joins, parabola] at h0 h1
    have hb : b * ((x 2 - x 0) * (x 2 - x 1)) = 0 := by linear_combination h1 - (x 1 + x 0) * h0
    have ha : a * ((x 1 - x 0) * (x 2 - x 1)) = 0 := by linear_combination (x 2 + x 0) * h0 - h1
    exact ⟨(mul_eq_zero.1 ha).resolve_right (mul_ne_zero n10 n21), (mul_eq_zero.1 hb).resolve_right (mul_ne_zero n20 n21)⟩
  · funext k; fin_cases k <;> simp [joins, parabola, s2] <;> field_simp <;> ring
  · funext k; fin_cases k <;> simp [joins, parabola, s3] <;> field_simp <;> ring
  · intro h
    field_simp at h
    apply mul_ne_zero n21 n43
    linear_combination h
  · field_simp

/-- For each number `c ≠ 0, 1` a pentagon whose coordinates are quotients of polynomials in `c`, with the cross ratio `c`. -/
theorem pentagon_exists {c : ℝ} (c0 : c ≠ 0) (c1 : c ≠ 1) : ∃ (q t : ℚ), c + q ≠ 0 ∧ 
    ∀ x : Fin 5 → ℝ, x = ![(t : ℝ), 0, 1, (q : ℝ) / (1 + q), (q : ℝ) / (c + q)] → Function.Injective x ∧ (x 3 - x 1) * (x 2 - x 4) / ((x 2 - x 3) * (x 4 - x 1)) = c := by
  obtain ⟨q, q0, hq⟩ : ∃ q : ℚ, 0 < q ∧ c + q ≠ 0 := by
    by_cases h : c + 1 = 0
    · exact ⟨2, by norm_num, by push_cast; intro h'; linarith⟩
    · exact ⟨1, one_pos, by push_cast; exact h⟩
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  have q1 : (1 : ℝ) + q ≠ 0 := by positivity
  obtain ⟨t, ht⟩ := exists_rat_gt (|(q : ℝ) / (1 + q)| + |(q : ℝ) / (c + q)| + 1)
  have t1 := abs_nonneg ((q : ℝ) / (1 + q)); have t2 := abs_nonneg ((q : ℝ) / (c + q))
  have t3 := le_abs_self ((q : ℝ) / (1 + q)); have t4 := le_abs_self ((q : ℝ) / (c + q))
  refine ⟨q, t, hq, fun x hx => ?_⟩
  have e0 : x 0 = t := by rw [hx]; rfl
  have e1 : x 1 = 0 := by rw [hx]; rfl
  have e2 : x 2 = 1 := by rw [hx]; rfl
  have e3 : x 3 = (q : ℝ) / (1 + q) := by rw [hx]; rfl
  have e4 : x 4 = (q : ℝ) / (c + q) := by rw [hx]; rfl
  have n01 : x 0 ≠ x 1 := by rw [e0, e1]; exact fun h => by linarith
  have n02 : x 0 ≠ x 2 := by rw [e0, e2]; exact fun h => by linarith
  have n03 : x 0 ≠ x 3 := by rw [e0, e3]; exact fun h => by linarith
  have n04 : x 0 ≠ x 4 := by rw [e0, e4]; exact fun h => by linarith
  have n12 : x 1 ≠ x 2 := by rw [e1, e2]; norm_num
  have n13 : x 1 ≠ x 3 := by rw [e1, e3]; positivity
  have n14 : x 1 ≠ x 4 := by rw [e1, e4]; exact (div_ne_zero q0'.ne' hq).symm
  have n23 : x 2 ≠ x 3 := by rw [e2, e3, ne_eq, eq_div_iff q1]; intro h; linarith
  have n24 : x 2 ≠ x 4 := by rw [e2, e4, ne_eq, eq_div_iff hq]; intro h; exact c0 (by linarith)
  have n34 : x 3 ≠ x 4 := by
    rw [e3, e4, ne_eq, div_eq_div_iff q1 hq]; intro h
    exact c1 (by have := mul_left_cancel₀ q0'.ne' h; linarith)
  refine ⟨fun i j h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; first | exact n01 | exact n02 | exact n03 | exact n04 | exact n12 | exact n13 | exact n14 | exact n23 | exact n24 | exact n34 | exact n01.symm | exact n02.symm | exact n03.symm | exact n04.symm | exact n12.symm | exact n13.symm | exact n14.symm | exact n23.symm | exact n24.symm | exact n34.symm)
  · have q0'' := q0'.ne'
    rw [e1, e2, e3, e4]; field_simp; ring_nf; field_simp

/-- **The example after Corollary 1.1.** Let `c ≠ 0, 1` be a real algebraic number and `d ≥ 4`. There is a projectively unique `d`-polytope with a marked pentagon such that the four lines that join one vertex of the
pentagon to the other four vertices, in one order, have the cross ratio `c` in every realization. -/
theorem pentagon_with_cross_ratio (d : ℕ) (hd : 4 ≤ d) (c : ℝ) (hc : IsAlgebraic ℚ c) (c0 : c ≠ 0) (c1 : c ≠ 1) :
    ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : Fin 5 → V) (G : Fin 5 → Fin 2 → ℝ), IsPolytope P ∧ ProjectivelyUnique P ∧ IsPolytope G ∧
      ∀ w : Realization P, IsFaceWithShape G w.1 e ∧ IsCrossRatio (joins w.1 e) c := by
  obtain ⟨q, t, hq, h⟩ := pentagon_exists c0 c1
  obtain ⟨inj, cr⟩ := h _ rfl
  set x : Fin 5 → ℝ := ![(t : ℝ), 0, 1, (q : ℝ) / (1 + q), (q : ℝ) / (c + q)] with hx
  have hG := parabola_polytope inj
  have hr := parabola_crossRatio inj
  rw [cr] at hr
  let S : Set (Unit → ℝ) := {y | y () = c}
  have sub : Subsingleton S := ⟨fun y z => Subtype.ext (funext fun i => (y.2.trans z.2.symm : y.1 () = z.1 ()))⟩
  have cn : ∀ r : ℚ, IsRegularOn S fun _ => (r : ℝ) := fun r => ⟨MvPolynomial.C r, 1, fun y => by simp⟩
  have rx : ∀ i, IsRegularOn S fun _ => x i := fun i => by
    fin_cases i
    · exact cn t
    · exact (by simpa using cn 0 : IsRegularOn S fun _ => (0 : ℝ))
    · exact (by simpa using cn 1 : IsRegularOn S fun _ => (1 : ℝ))
    · exact (by simpa using cn (q / (1 + q)) : IsRegularOn S fun _ => (q : ℝ) / (1 + q))
    · refine ⟨MvPolynomial.C q, MvPolynomial.X () + MvPolynomial.C q, fun y => ?_⟩
      have hy : y.1 () = c := y.2
      simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hy, eq_ratCast]
      exact ⟨hq, rfl⟩
  have rG : ∀ i a, IsRegularOn S fun _ => parabola x i a := fun i a => by
    fin_cases a
    · exact rx i
    · obtain ⟨p, r, h⟩ := rx i
      exact ⟨p ^ 2, r ^ 2, fun y => ⟨by rw [map_pow]; exact pow_ne_zero _ (h y).1, by rw [map_pow, map_pow, ← div_pow, ← (h y).2]; rfl⟩⟩
  obtain ⟨V, fV, P, e, Θ, -, h2, -, -, h3⟩ := ((theorem_A 2 d).2 ⟨by omega, hd⟩).1 (Fin 5) (parabola x) hG Unit S (fun _ => ⟨parabola x, hG, fun Z => by simp⟩) (point_basic hc) ⟨fun _ => c, rfl⟩ rG 0
  exact ⟨V, fV, P, e, parabola x, h2, unique_of_one_class h2 Θ.injective.subsingleton, hG, fun w => ⟨h3 w, crossRatio_shape (h3 w) hr⟩⟩

/-- **The converse.** If the lines that join one vertex of a list of five vertices of a polytope to the other four have the same cross ratio `c` in all realizations of the polytope, then `c` is algebraic. The polytope has any dimension. -/
theorem constant_cross_ratio_algebraic {V : Type} [Fintype V] {d : ℕ} {P : V → Fin d → ℝ} (hP : IsPolytope P) (e : Fin 5 → V) (c : ℝ) (h : ∀ w : Realization P, IsCrossRatio (joins w.1 e) c) : IsAlgebraic ℚ c := by
  obtain ⟨w, aw, w1, w2⟩ := (PT4.Gf.near_poly P hP).alg
  have hc := h ⟨fun i k => w (i, k), w1, w2⟩
  set W : V → Fin d → ℝ := fun i k => w (i, k)
  have al : ∀ i k, IsAlgebraic ℚ (joins W e i k) := fun i k => (aw _).sub (aw _)
  -- two coordinates in which the first two directions are independent
  obtain ⟨li, α, β, γ, δ, h2, h3, a0, b0, g0, d0, n, rfl⟩ := id hc
  obtain ⟨p, r, hD⟩ : ∃ p r, joins W e 0 p * joins W e 1 r - joins W e 0 r * joins W e 1 p ≠ 0 := by
    by_contra q; push Not at q
    have u0 : joins W e 0 ≠ 0 := by simpa using li.ne_zero 0
    obtain ⟨p, hp⟩ := Function.ne_iff.1 u0
    have := LinearIndependent.pair_iff.1 li (joins W e 1 p) (-joins W e 0 p) (funext fun r => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination -q p r)
    exact hp (by simpa using this.2)
  have key := crossRatio_det hc (LinearMap.proj p) (LinearMap.proj r)
  simp only [LinearMap.proj_apply] at key
  have e3 : ∀ m, joins W e 3 m = γ * joins W e 0 m + δ * joins W e 1 m := fun m => by rw [h3]; rfl
  have e2 : ∀ m, joins W e 2 m = α * joins W e 0 m + β * joins W e 1 m := fun m => by rw [h2]; rfl
  have nz : (joins W e 0 p * joins W e 3 r - joins W e 3 p * joins W e 0 r) * (joins W e 1 p * joins W e 2 r - joins W e 2 p * joins W e 1 r) ≠ 0 := by
    have : (joins W e 0 p * joins W e 3 r - joins W e 3 p * joins W e 0 r) * (joins W e 1 p * joins W e 2 r - joins W e 2 p * joins W e 1 r) = -(α * δ) * (joins W e 0 p * joins W e 1 r - joins W e 0 r * joins W e 1 p) ^ 2 := by
      rw [e3, e3, e2, e2]; ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero a0 d0)) (pow_ne_zero _ hD)
  rw [eq_div_of_mul_eq nz key, div_eq_mul_inv]
  have D : ∀ i j, IsAlgebraic ℚ (joins W e i p * joins W e j r - joins W e j p * joins W e i r) := fun i j => ((al _ _).mul (al _ _)).sub ((al _ _).mul (al _ _))
  exact ((D 0 2).mul (D 1 3)).mul ((D 0 3).mul (D 1 2)).inv

end MarkedFacets.Remarks

#print axioms MarkedFacets.Remarks.pentagon_with_cross_ratio
#print axioms MarkedFacets.Remarks.constant_cross_ratio_algebraic
