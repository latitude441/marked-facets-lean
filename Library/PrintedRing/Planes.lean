/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.CyclicIdentity
public import Library.LocalStructure.IntegerFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The planes over a ring with points

=== SOURCE
Section A.10, proof of (R2), "the planes": three square caps in one row and the cyclic identity put four consecutive vectors of one polygon in the span of three; so the vectors of each polygon span a free module of rank 3, the two modules meet in a line, and the forms of the valid cells have the normal form of the lock.

=== HAND PROOF
Let (A, Ω) be a ring with points. Let vectors V(i), U(j), W(c) and forms F(t, r) of the valid cells over A be given, with F = 0 at the incidences and F > 0 at the points of Ω off them.
(1) Let c be a square cap in the row j at the column i. The forms of the cells (i, j+1), (i+1, j+1) are 0 at W(c), so W(c) = x V(i) + y U(j) + b U(j+1), because V(i-1), V(i), V(i+1), U(j), U(j+1) is a basis (`comb`). In the same way W(c) = x' V(i) + d U(j-2) + d' U(j-1). At each point b ≠ 0 (`bne`), so b is a unit. The form F(i, j-1) is 0 at V(i), U(j-2), U(j-1), so b F(U(j+1)) + y F(U(j)) = 0 and y is a unit. Divide by y: U(j) + β U(j+1) - d U(j-2) - d' U(j-1) = δ V(i) with a unit β (`capRel`).
(2) Take three caps with the columns i₁, i₂, i₃ and δ₁, δ₂, δ₃. The form F(i_q, j-1) at the relations of l and of q gives (β_l - β_q) F(i_q, j-1)(U(j+1)) = δ_l F(i_q, j-1)(V(i_l)). So δ_l t_ql = -δ_q t_lq with factors t that are positive at the points. The cyclic identity (`cyc3`) gives δ₁ = δ₂ = δ₃ = 0. So U(j+1) is in the span of U(j-2), U(j-1), U(j) (`next3`).
(3) By induction all U(k) are in the span of three consecutive ones, and then in the span of each three consecutive ones, because the matrix between them is a unit at each point (`planeR`). The same is true for the V(i).
(4) Take a basis V(i-1), V(i), V(i+1), U(r-1), U(r) at a valid cell and write U(r+1) in it. The part o in the V is in both spans. At each point the forms of all valid cells are positive at o, by the sign argument of the real lock (`osign`). In the basis o, V(i-1), V(i), U(r-1), U(r) the form F(t, r) divided by F(t, r)(o) has two coordinates that depend on t only and two that depend on r only: they solve two linear equations with a unit determinant (`normalR`).

=== STATEMENTS
`TabR`, **`next3`**, **`planeR`**, **`normalR`**.
FIDELITY. `TabR Ω ok rim V U W F` is the table over the ring: zeros at the incidences in A, and positive at each point of Ω off them. `Comb` lists the combinatorial facts of the lock that the proof uses; they are proved for the lock in the release. `normalR` gives an invertible matrix M over A, points a(t), b(r) of A², and factors k(t, r), positive at the points, with F(t, r) = k(t, r) [a(t), b(r)] M, where [p, q] is the form 1, p, q.
-/

open scoped Matrix
open Module PT4.Red

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

open PT4.SlackRing (RealPointed cyc3)

section lin

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)}

/-- a vector at a point -/
def pp (p : A →+* ℝ) {n : ℕ} (x : Fin n → A) : Fin n → ℝ := fun k => p (x k)

theorem pp_dot (p : A →+* ℝ) {n : ℕ} (x y : Fin n → A) : p (x ⬝ᵥ y) = pp p x ⬝ᵥ pp p y := by simp [pp, dotProduct, map_sum]

theorem pp_smul (p : A →+* ℝ) {n : ℕ} (c : A) (x : Fin n → A) : pp p (c • x) = p c • pp p x := by funext k; simp [pp]

theorem pp_add (p : A →+* ℝ) {n : ℕ} (x y : Fin n → A) : pp p (x + y) = pp p x + pp p y := by funext k; simp [pp]

theorem pp_mulVec (p : A →+* ℝ) {k n : ℕ} (M : Matrix (Fin k) (Fin n) A) (x : Fin n → A) : pp p (M *ᵥ x) = (M.map p) *ᵥ pp p x := by
  funext i; simp [pp, Matrix.mulVec, dotProduct, map_sum]

theorem det_unitR (H : RealPointed A Ω) {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (h : ∀ p ∈ Ω, (M.map p).det ≠ 0) : IsUnit M.det :=
  H.unit _ fun p hp => by rw [RingHom.map_det]; exact h p hp

theorem unit_li (H : RealPointed A Ω) {n : ℕ} (x : Fin n → Fin n → A) (h : ∀ p ∈ Ω, LinearIndependent ℝ fun i => pp p (x i)) : IsUnit (Matrix.of x).det := by
  refine det_unitR H _ fun p hp => ?_
  have : LinearIndependent ℝ ((Matrix.of x).map p).row := h p hp
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 this)).ne_zero

/-- vectors that are independent at each point generate A^n -/
theorem genR (H : RealPointed A Ω) {n : ℕ} (x : Fin n → Fin n → A) (h : ∀ p ∈ Ω, LinearIndependent ℝ fun i => pp p (x i)) (w : Fin n → A) : ∃ c : Fin n → A, w = ∑ i, c i • x i := by
  have hu := unit_li H x h
  refine ⟨w ᵥ* (Matrix.of x)⁻¹, ?_⟩
  have e : (w ᵥ* (Matrix.of x)⁻¹) ᵥ* (Matrix.of x) = w := by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  conv_lhs => rw [← e]
  rw [Matrix.vecMul_eq_sum]; rfl

/-- three vectors in the span of three others that are independent at each point have the same span -/
theorem span3 (H : RealPointed A Ω) {n : ℕ} {x y : Fin 3 → Fin n → A} (hy : ∀ k, y k ∈ Submodule.span A (Set.range x)) (h : ∀ p ∈ Ω, ∀ c : Fin 3 → ℝ, ∑ k, c k • pp p (y k) = 0 → c = 0) (k : Fin 3) :
    x k ∈ Submodule.span A (Set.range y) := by
  choose N hN using fun k => (Submodule.mem_span_range_iff_exists_fun A).1 (hy k)
  let M : Matrix (Fin 3) (Fin 3) A := Matrix.of N
  have e : M * Matrix.of x = Matrix.of y := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← hN i, Finset.sum_apply]; rfl
  have hu : IsUnit M.det := det_unitR H _ fun p hp q => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 q
    refine v0 (h p hp v ?_)
    have e' : (M.map p) * (Matrix.of x).map p = (Matrix.of y).map p := by rw [← Matrix.map_mul, e]
    have k1 : v ᵥ* (Matrix.of y).map p = 0 := by rw [← e', ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
    rw [Matrix.vecMul_eq_sum] at k1
    exact k1
  have e2 : Matrix.of x = M⁻¹ * Matrix.of y := by rw [← e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  refine (Submodule.mem_span_range_iff_exists_fun A).2 ⟨M⁻¹ k, ?_⟩
  funext j
  have := congrFun (congrFun e2 k) j
  rw [Matrix.mul_apply] at this
  rw [Finset.sum_apply]
  exact this.symm

/-- the linear form of a vector -/
def dl {n : ℕ} (a : Fin n → ℝ) : Dual ℝ (Fin n → ℝ) where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a x y
  map_smul' c x := dotProduct_smul c a x

/-- the form [p, q]: 1, p, q -/
def tPR (a b : A × A) : Fin 5 → A := ![1, a.1, a.2, b.1, b.2]

theorem tPR_dot (a b : A × A) (x : Fin 5 → A) : tPR a b ⬝ᵥ x = x 0 + a.1 * x 1 + a.2 * x 2 + b.1 * x 3 + b.2 * x 4 := by
  simp [tPR, dotProduct, Fin.sum_univ_five]

/-- two linear equations with a unit determinant have one solution -/
theorem two_eqR {x0 x1 x2 y0 y1 y2 c1 c2 d1 d2 : A} (u : IsUnit (x1 * y2 - x2 * y1)) (h1 : x0 + c1 * x1 + c2 * x2 = 0) (h2 : y0 + c1 * y1 + c2 * y2 = 0)
    (k1 : x0 + d1 * x1 + d2 * x2 = 0) (k2 : y0 + d1 * y1 + d2 * y2 = 0) : c1 = d1 ∧ c2 = d2 := by
  constructor
  · exact sub_eq_zero.1 (u.mul_left_eq_zero.1 (show (c1 - d1) * _ = 0 by linear_combination y2 * (h1 - k1) - x2 * (h2 - k2)))
  · exact sub_eq_zero.1 (u.mul_left_eq_zero.1 (show (c2 - d2) * _ = 0 by linear_combination -y1 * (h1 - k1) + x1 * (h2 - k2)))

end lin

section table

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)} {n m : ℕ} {κ : Type}

/-- the combinatorial facts of the lock that the proof uses, for one polygon -/
structure Comb (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) : Prop where
  off : ∀ c, ∃ t r, ok t r ∧ ¬ rim c t r
  row : ∀ r a b, ∃ t, ok t r ∧ t ≠ a ∧ t ≠ b
  dom : ∃ j₀ : ZMod m, ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → Three ok rim j

/-- the table over the ring: 0 at the incidences, positive at the points off them -/
structure TabR (Ω : Set (A →+* ℝ)) (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) (V : ZMod n → Fin 5 → A) (U : ZMod m → Fin 5 → A) (W : κ → Fin 5 → A) (F : ZMod n → ZMod m → Fin 5 → A) : Prop where
  zv : ∀ t r, ok t r → ∀ i, t = i ∨ t = i + 1 → F t r ⬝ᵥ V i = 0
  zu : ∀ t r, ok t r → ∀ j, r = j ∨ r = j + 1 → F t r ⬝ᵥ U j = 0
  zw : ∀ t r, ok t r → ∀ c, rim c t r → F t r ⬝ᵥ W c = 0
  pv : ∀ t r, ok t r → ∀ i, ¬ (t = i ∨ t = i + 1) → ∀ p ∈ Ω, 0 < p (F t r ⬝ᵥ V i)
  pu : ∀ t r, ok t r → ∀ j, ¬ (r = j ∨ r = j + 1) → ∀ p ∈ Ω, 0 < p (F t r ⬝ᵥ U j)
  pw : ∀ t r, ok t r → ∀ c, ¬ rim c t r → ∀ p ∈ Ω, 0 < p (F t r ⬝ᵥ W c)

variable {V : ZMod n → Fin 5 → A} {U : ZMod m → Fin 5 → A} {W : κ → Fin 5 → A} {F : ZMod n → ZMod m → Fin 5 → A} {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop}

theorem TabR.swap (T : TabR Ω ok rim V U W F) : TabR Ω (fun r t => ok t r) (fun c r t => rim c t r) U V W (fun r t => F t r) :=
  ⟨fun r t o => T.zu t r o, fun r t o => T.zv t r o, fun r t o => T.zw t r o, fun r t o => T.pu t r o, fun r t o => T.pv t r o, fun r t o => T.pw t r o⟩

/-- the real table at a point -/
theorem TabR.side (T : TabR Ω ok rim V U W F) (C : Comb ok rim) {p : A →+* ℝ} (hp : p ∈ Ω) : Side (fun i => pp p (V i)) (fun j => pp p (U j)) (fun c => pp p (W c)) (fun t r => dl (pp p (F t r))) ok rim := by
  have key : ∀ {Q : Prop} {a : A}, (Q → a = 0) → (¬ Q → ∀ p ∈ Ω, 0 < p a) → 0 ≤ p a ∧ (p a = 0 ↔ Q) := fun {Q a} h1 h2 => by
    by_cases q : Q
    · rw [h1 q, map_zero]; exact ⟨le_rfl, fun _ => q, fun _ => rfl⟩
    · have := h2 q p hp; exact ⟨this.le, fun k => absurd k this.ne', fun k => absurd k q⟩
  refine ⟨fun t r o i => ?_, fun t r o j => ?_, fun t r o c => ?_, C.off, C.row, C.dom⟩
  · have := key (T.zv t r o i) (T.pv t r o i); rw [pp_dot] at this; exact this
  · have := key (T.zu t r o j) (T.pu t r o j); rw [pp_dot] at this; exact this
  · have := key (T.zw t r o c) (T.pw t r o c); rw [pp_dot] at this; exact this

theorem ne_or {a b c : ZMod n} (h1 : a ≠ b) (h2 : a ≠ c) : ¬ (a = b ∨ a = c) := fun h => h.elim h1 h2

/-- a vector at which the forms of the cells (i, r), (i + 1, r) are 0 is a combination of V(i), U(r - 1), U(r) -/
theorem comb (H : RealPointed A Ω) (hn : 4 ≤ n) (hm : 4 ≤ m) (C : Comb ok rim) (T : TabR Ω ok rim V U W F) (i : ZMod n) (r : ZMod m) (o1 : ok i r) (o2 : ok (i + 1) r) (w : Fin 5 → A)
    (w1 : F i r ⬝ᵥ w = 0) (w2 : F (i + 1) r ⬝ᵥ w = 0) : ∃ a b c : A, w = a • V i + b • U (r - 1) + c • U r := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have li : ∀ p ∈ Ω, LinearIndependent ℝ fun k => pp p ((![V (i - 1), V i, V (i + 1), U (r - 1), U r] : Fin 5 → Fin 5 → A) k) := fun p hp => by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_five] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn hm (T.side C hp) i r o1 o2 hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  obtain ⟨g, q⟩ := genR H _ li w
  rw [Fin.sum_univ_five] at q
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at q
  have hc : g 2 = 0 := by
    have e1 := congrArg (fun x => F i r ⬝ᵥ x) q
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, w1, T.zv i r o1 (i - 1) (.inr (by ring)), T.zv i r o1 i (.inl rfl), T.zu i r o1 (r - 1) (.inr (by ring)), T.zu i r o1 r (.inl rfl), mul_zero, zero_add, add_zero] at e1
    have u : IsUnit (F i r ⬝ᵥ V (i + 1)) := H.unit _ fun p hp => (T.pv i r o1 (i + 1) (ne_or (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))) p hp).ne'
    exact u.mul_left_eq_zero.1 e1.symm
  have ha : g 0 = 0 := by
    have e1 := congrArg (fun x => F (i + 1) r ⬝ᵥ x) q
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, w2, T.zv (i + 1) r o2 (i + 1) (.inl rfl), T.zv (i + 1) r o2 i (.inr rfl), T.zu (i + 1) r o2 (r - 1) (.inr (by ring)), T.zu (i + 1) r o2 r (.inl rfl), mul_zero, add_zero] at e1
    have u : IsUnit (F (i + 1) r ⬝ᵥ V (i - 1)) := H.unit _ fun p hp => (T.pv (i + 1) r o2 (i - 1) (ne_or (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))) p hp).ne'
    exact u.mul_left_eq_zero.1 e1.symm
  refine ⟨g 1, g 3, g 4, ?_⟩
  rw [q, ha, hc]; simp

/-- over ℝ: the coefficient of U(j + 1) in a square cap is not 0 -/
theorem bne {V : ZMod n → Fin 5 → ℝ} {U : ZMod m → Fin 5 → ℝ} {W : κ → Fin 5 → ℝ} {F : ZMod n → ZMod m → Dual ℝ (Fin 5 → ℝ)} (hm : 4 ≤ m) (h : Side V U W F ok rim)
    {i : ZMod n} {j : ZMod m} {c : κ} (D : Dom ok rim c i j) {x y b x' d d' : ℝ} (e : W c = x • V i + y • U j + b • U (j + 1)) (e' : W c = x' • V i + d • U (j - 2) + d' • U (j - 1)) : b ≠ 0 := by
  have n1 := nz1 hm
  have n2 := nz2 hm
  intro b0
  rw [b0, zero_smul, add_zero] at e
  have q := e.symm.trans e'
  obtain ⟨⟨o1, -, -, -⟩, -, t, ot, rt, t1, t2⟩ := D
  have xx : x = x' := by
    by_contra k
    have k' := sub_ne_zero.2 k
    have q0 : (x - x') • V i = d • U (j - 2) + d' • U (j - 1) + (-y) • U j := by linear_combination (norm := module) q
    -- the cell (i, j - 1) gives y = 0
    have a1 := congrArg (F i (j - 1)) q0
    simp only [map_add, map_smul, smul_eq_mul, v0 h o1 (i := i) (.inl rfl), u0 h o1 (j := j - 2) (.inr (by ring)), u0 h o1 (j := j - 1) (.inl rfl), mul_zero, zero_add] at a1
    have y0 : -y = 0 := (mul_eq_zero.1 a1.symm).resolve_right (up h o1 (j := j) (fun z => n1 (by linear_combination -z)) (fun z => n2 (by linear_combination -z))).ne'
    rw [y0, zero_smul, add_zero] at q0
    obtain ⟨s, os, s1, s2⟩ := h.row (j - 1) i (i + 1)
    have a2 := congrArg (F s (j - 1)) q0
    simp only [map_add, map_smul, smul_eq_mul, u0 h os (j := j - 2) (.inr (by ring)), u0 h os (j := j - 1) (.inl rfl), mul_zero, zero_add] at a2
    exact (mul_ne_zero k' (vp h os s1 s2).ne') a2
  subst xx
  have z : d • U (j - 1 - 1) + d' • U (j - 1) + (-y) • U (j - 1 + 1) = 0 := by
    rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring]
    linear_combination (norm := module) -q
  obtain ⟨-, -, y0⟩ := ind3 hm h (j - 1) z
  have y0' : y = 0 := neg_eq_zero.1 y0
  rw [y0', zero_smul, add_zero] at e
  have w1 := w0 h ot rt
  rw [e, map_smul, smul_eq_mul] at w1
  have hx : x = 0 := (mul_eq_zero.1 w1).resolve_right (vp h ot t1 t2).ne'
  exact Wne h c (by rw [e, hx, zero_smul])

/-- THE RELATION OF A SQUARE CAP: U(j) + β U(j + 1) - d U(j - 2) - d' U(j - 1) = δ V(i) with a unit β -/
theorem capRel (H : RealPointed A Ω) (hn : 4 ≤ n) (hm : 4 ≤ m) (C : Comb ok rim) (T : TabR Ω ok rim V U W F) {i : ZMod n} {j : ZMod m} {c : κ} (D : Dom ok rim c i j) :
    ∃ β d d' δ : A, IsUnit β ∧ U j + β • U (j + 1) - d • U (j - 2) - d' • U (j - 1) = δ • V i := by
  have n1 := nz1 hm
  have n2 := nz2 hm
  have n3 := nz3 hm
  obtain ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, -⟩ := id D
  obtain ⟨x, y, b, q⟩ := comb H hn hm C T i (j + 1) o3 o4 (W c) (T.zw _ _ o3 c r3) (T.zw _ _ o4 c r4)
  obtain ⟨x', d, d', q'⟩ := comb H hn hm C T i (j - 1) o1 o2 (W c) (T.zw _ _ o1 c r1) (T.zw _ _ o2 c r2)
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  have b0 : ∀ p ∈ Ω, p b ≠ 0 := fun p hp => by
    refine bne hm (T.side C hp) D (x := p x) (y := p y) (x' := p x') (d := p d) (d' := p d') ?_ ?_
    · show pp p (W c) = _
      rw [q, pp_add, pp_add, pp_smul, pp_smul, pp_smul]
    · show pp p (W c) = _
      rw [q', pp_add, pp_add, pp_smul, pp_smul, pp_smul]
  have ub : IsUnit b := H.unit _ b0
  have e : y • U j + b • U (j + 1) - d • U (j - 2) - d' • U (j - 1) = (x' - x) • V i := by
    have := q.symm.trans q'
    linear_combination (norm := module) this
  have e1 := congrArg (fun v => F i (j - 1) ⬝ᵥ v) e
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, T.zv i _ o1 i (.inl rfl), T.zu i _ o1 (j - 2) (.inr (by ring)), T.zu i _ o1 (j - 1) (.inl rfl), mul_zero, sub_zero] at e1
  have uy : IsUnit y := H.unit _ fun p hp y0 => by
    have k := congrArg p e1
    rw [map_add, map_mul, map_mul, y0, zero_mul, zero_add, map_zero] at k
    exact mul_ne_zero (b0 p hp) (T.pu i _ o1 (j + 1) (ne_or (fun z => n2 (by linear_combination -z)) (fun z => n3 (by linear_combination -z))) p hp).ne' k
  obtain ⟨yi, hy⟩ := uy.exists_left_inv
  refine ⟨yi * b, yi * d, yi * d', yi * (x' - x), (IsUnit.of_mul_eq_one y hy).mul ub, ?_⟩
  have := congrArg (fun v => yi • v) e
  simp only [smul_add, smul_sub, smul_smul, hy, one_smul] at this
  exact this

/-- THE CYCLIC STEP: with three square caps in the row j, U(j + 1) is in the span of the three vectors before it -/
theorem next3 (H : RealPointed A Ω) (hn : 4 ≤ n) (hm : 4 ≤ m) (C : Comb ok rim) (T : TabR Ω ok rim V U W F) (j : ZMod m) (D : Three ok rim j) : ∃ a b c : A, U (j + 1) = a • U (j - 2) + b • U (j - 1) + c • U j := by
  have n1 := nz1 hm
  have n2 := nz2 hm
  have n3 := nz3 hm
  obtain ⟨c₁, c₂, c₃, i₁, i₂, i₃, D1, D2, D3, f12, f13, f23⟩ := D
  obtain ⟨β1, d1, d1', δ1, u1, e1⟩ := capRel H hn hm C T D1
  obtain ⟨β2, d2, d2', δ2, u2, e2⟩ := capRel H hn hm C T D2
  obtain ⟨β3, d3, d3', δ3, u3, e3⟩ := capRel H hn hm C T D3
  have val : ∀ {i : ZMod n} {β d d' δ : A}, U j + β • U (j + 1) - d • U (j - 2) - d' • U (j - 1) = δ • V i → ∀ q, ok q (j - 1) →
      F q (j - 1) ⬝ᵥ U j + β * (F q (j - 1) ⬝ᵥ U (j + 1)) = δ * (F q (j - 1) ⬝ᵥ V i) := fun {i β d d' δ} e q o => by
    have k := congrArg (fun v => F q (j - 1) ⬝ᵥ v) e
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, T.zu q _ o (j - 2) (.inr (by ring)), T.zu q _ o (j - 1) (.inl rfl), mul_zero, sub_zero] at k
    exact k
  have o1 := D1.1.1; have o2 := D2.1.1; have o3 := D3.1.1
  have pU : ∀ {q}, ok q (j - 1) → ∀ p ∈ Ω, 0 < p (F q (j - 1) ⬝ᵥ U (j + 1)) := fun {q} o p hp =>
    T.pu q _ o (j + 1) (ne_or (fun z => n2 (by linear_combination -z)) (fun z => n3 (by linear_combination -z))) p hp
  have pV : ∀ {q i}, ok q (j - 1) → Apart i q → ∀ p ∈ Ω, 0 < p (F q (j - 1) ⬝ᵥ V i) := fun {q i} o a p hp => T.pv q _ o i (ne_or (Ne.symm a.1) a.2.2) p hp
  have ap : ∀ {a b : ZMod n}, Apart a b → Apart b a := fun h => ⟨h.1.symm, h.2.2, h.2.1⟩
  have z : ∀ {q β d d' δ}, U j + β • U (j + 1) - d • U (j - 2) - d' • U (j - 1) = δ • V q → ok q (j - 1) → F q (j - 1) ⬝ᵥ U j + β * (F q (j - 1) ⬝ᵥ U (j + 1)) = 0 := fun {q β d d' δ} e o => by
    have k := val e q o; rw [T.zv q _ o q (.inl rfl), mul_zero] at k; exact k
  have mulpos : ∀ {a b : A}, (∀ p ∈ Ω, 0 < p a) → (∀ p ∈ Ω, 0 < p b) → ∀ p ∈ Ω, 0 < p (a * b) := fun ha hb p hp => by rw [map_mul]; exact mul_pos (ha p hp) (hb p hp)
  have k11 := z e1 o1; have k22 := z e2 o2; have k33 := z e3 o3
  have k12 := val e1 i₂ o2; have k13 := val e1 i₃ o3
  have k21 := val e2 i₁ o1; have k23 := val e2 i₃ o3
  have k31 := val e3 i₁ o1; have k32 := val e3 i₂ o2
  have cy := (cyc3 H (e1 := δ1) (e2 := δ2) (e3 := δ3)
    (t21 := (F i₂ (j - 1) ⬝ᵥ V i₁) * (F i₁ (j - 1) ⬝ᵥ U (j + 1))) (t12 := (F i₁ (j - 1) ⬝ᵥ V i₂) * (F i₂ (j - 1) ⬝ᵥ U (j + 1)))
    (t32 := (F i₃ (j - 1) ⬝ᵥ V i₂) * (F i₂ (j - 1) ⬝ᵥ U (j + 1))) (t23 := (F i₂ (j - 1) ⬝ᵥ V i₃) * (F i₃ (j - 1) ⬝ᵥ U (j + 1)))
    (t13 := (F i₁ (j - 1) ⬝ᵥ V i₃) * (F i₃ (j - 1) ⬝ᵥ U (j + 1))) (t31 := (F i₃ (j - 1) ⬝ᵥ V i₁) * (F i₁ (j - 1) ⬝ᵥ U (j + 1)))
    (by linear_combination (F i₁ (j - 1) ⬝ᵥ U (j + 1)) * (k22 - k12) + (F i₂ (j - 1) ⬝ᵥ U (j + 1)) * (k11 - k21))
    (by linear_combination (F i₂ (j - 1) ⬝ᵥ U (j + 1)) * (k33 - k23) + (F i₃ (j - 1) ⬝ᵥ U (j + 1)) * (k22 - k32))
    (by linear_combination (F i₃ (j - 1) ⬝ᵥ U (j + 1)) * (k11 - k31) + (F i₁ (j - 1) ⬝ᵥ U (j + 1)) * (k33 - k13))
    (mulpos (pV o1 (ap f12)) (pU o2)) (mulpos (pV o2 f12) (pU o1)) (mulpos (pV o2 (ap f23)) (pU o3)) (mulpos (pV o3 f23) (pU o2)) (mulpos (pV o3 f13) (pU o1)) (mulpos (pV o1 (ap f13)) (pU o3))).1
  rw [cy, zero_smul] at e1
  obtain ⟨bi, hb⟩ := u1.exists_left_inv
  refine ⟨bi * d1, bi * d1', -bi, ?_⟩
  have k := congrArg (fun v => bi • v) e1
  simp only [smul_add, smul_sub, smul_smul, hb, one_smul, smul_zero] at k
  linear_combination (norm := module) k

/-- THE PLANES: each vector U(k) is a combination over A of each three consecutive ones -/
theorem planeR [NeZero m] (H : RealPointed A Ω) (hn : 4 ≤ n) (hm : 4 ≤ m) (C : Comb ok rim) (T : TabR Ω ok rim V U W F) (j k : ZMod m) : ∃ a b c : A, U k = a • U (j - 1) + b • U j + c • U (j + 1) := by
  obtain ⟨j₀, hj⟩ := C.dom
  let S := Submodule.span A (Set.range ![U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)])
  have key : ∀ u : ℕ, u + 3 ≤ m → U (j₀ + 1 + u) ∈ S ∧ U (j₀ + 2 + u) ∈ S ∧ U (j₀ + 3 + u) ∈ S := by
    intro u
    induction u with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      exact ⟨Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩, Submodule.subset_span ⟨2, rfl⟩⟩
    | succ u ih =>
      intro hu
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have e1 : j₀ + 1 + ((u + 1 : ℕ) : ZMod m) = j₀ + 2 + u := by push_cast; ring
      have e2 : j₀ + 2 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u := by push_cast; ring
      have e3 : j₀ + 3 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u + 1 := by push_cast; ring
      rw [e1, e2, e3]
      refine ⟨h2, h3, ?_⟩
      have k3 : ((u + 3 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k2 : ((u + 2 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k1 : ((u + 1 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      push_cast at k1 k2 k3
      obtain ⟨a, b, c, q⟩ := next3 H hn hm C T (j₀ + 3 + u) (hj _ (fun x => k3 (by linear_combination x)) (fun x => k2 (by linear_combination x)) (fun x => k1 (by linear_combination x)))
      rw [show j₀ + 3 + (u : ZMod m) - 2 = j₀ + 1 + u by ring, show j₀ + 3 + (u : ZMod m) - 1 = j₀ + 2 + u by ring] at q
      rw [q]
      exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (S.smul_mem _ h3)
  have all : ∀ k, U k ∈ S := by
    intro k
    obtain ⟨w, hw, hk⟩ : ∃ w : ℕ, w < m ∧ k = j₀ + 1 + w := ⟨(k - j₀ - 1).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
    obtain ⟨_, l2, l3⟩ := key (m - 3) (by omega)
    rcases Nat.lt_or_ge w (m - 2) with c | c
    · rw [hk]; exact (key w (by omega)).1
    rcases Nat.lt_or_ge w (m - 1) with c' | c'
    · have : ((w : ℕ) : ZMod m) = 1 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 1 + (m - 3) by omega]; push_cast; ring
      rw [hk, this]
      convert l2 using 2; ring
    · have : ((w : ℕ) : ZMod m) = 2 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 2 + (m - 3) by omega]; push_cast; ring
      rw [hk, this]
      convert l3 using 2; ring
  have hs := span3 H (x := ![U (j₀ + 1), U (j₀ + 2), U (j₀ + 3)]) (y := ![U (j - 1), U j, U (j + 1)]) (fun k => by fin_cases k <;> exact all _) (fun p hp c hc => by
    rw [Fin.sum_univ_three] at hc
    obtain ⟨a0, a1, a2⟩ := ind3 hm (T.side C hp) j hc
    funext k; fin_cases k
    · exact a0
    · exact a1
    · exact a2)
  have le : S ≤ Submodule.span A (Set.range ![U (j - 1), U j, U (j + 1)]) := Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hs k)
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (le (all k))
  rw [Fin.sum_univ_three] at hg
  exact ⟨g 0, g 1, g 2, hg.symm⟩

/-- over ℝ: a vector in both planes at which one form of a valid cell is positive is positive at all of them -/
theorem osign {V : ZMod n → Fin 5 → ℝ} {U : ZMod m → Fin 5 → ℝ} {W : κ → Fin 5 → ℝ} {F : ZMod n → ZMod m → Dual ℝ (Fin 5 → ℝ)} [NeZero n] [NeZero m] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok) {o : Fin 5 → ℝ} (o1 : o ∈ Submodule.span ℝ (Set.range V)) (o2 : o ∈ Submodule.span ℝ (Set.range U))
    {t0 : ZMod n} {r0 : ZMod m} (k0 : ok t0 r0) (p0 : 0 < F t0 r0 o) : ∀ t r, ok t r → 0 < F t r o := by
  have pU := planes hn hm (by simp) h
  have pV := planes hm hn (by simp) h'
  choose s hs using sgn hn h pV o1
  choose s' hs' using sgn hm h' pU o2
  obtain ⟨z, za, _⟩ := conn s s' fun t r k => (hs t r k).symm.trans (hs' r t k)
  have all : ∀ t r, ok t r → SignType.sign (F t r o) = z := fun t r k => (hs t r k).trans (za t)
  have z1 : z = 1 := by rw [← all t0 r0 k0, sign_pos p0]
  exact fun t r k => sign_eq_one_iff.1 ((all t r k).trans z1)

/-- THE NORMAL FORM: in a basis of A^5 the forms of the valid cells are k(t, r) [a(t), b(r)] -/
theorem normalR [NeZero n] [NeZero m] (H : RealPointed A Ω) (hn : 4 ≤ n) (hm : 4 ≤ m) (C : Comb ok rim) (C' : Comb (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok) (T : TabR Ω ok rim V U W F) :
    ∃ (M : Matrix (Fin 5) (Fin 5) A) (a : ZMod n → A × A) (b : ZMod m → A × A) (k : ZMod n → ZMod m → A), IsUnit M.det ∧ (∀ i, (M *ᵥ V i) 3 = 0 ∧ (M *ᵥ V i) 4 = 0) ∧ (∀ j, (M *ᵥ U j) 1 = 0 ∧ (M *ᵥ U j) 2 = 0) ∧
      ∀ t r, ok t r → (∀ p ∈ Ω, 0 < p (k t r)) ∧ F t r = k t r • (tPR (a t) (b r) ᵥ* M) := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have m1 := nz1 hm
  have m2 := nz2 hm
  obtain ⟨j₀, hj⟩ := C.dom
  obtain ⟨c, _, _, i, _, _, ⟨⟨_, _, o3, o4⟩, _⟩, _⟩ := hj (j₀ + 3) (fun x => nz3 hm (by linear_combination x)) (fun x => m2 (by linear_combination x)) (fun x => m1 (by linear_combination x))
  generalize j₀ + 3 + 1 = s at o3 o4
  have li : ∀ p ∈ Ω, LinearIndependent ℝ fun k => pp p ((![V (i - 1), V i, V (i + 1), U (s - 1), U s] : Fin 5 → Fin 5 → A) k) := fun p hp => by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_five] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn hm (T.side C hp) i s o3 o4 hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  obtain ⟨g, q⟩ := genR H _ li (U (s + 1))
  rw [Fin.sum_univ_five] at q
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at q
  -- the common line
  obtain ⟨o, ho⟩ : ∃ o : Fin 5 → A, o = g 0 • V (i - 1) + g 1 • V i + g 2 • V (i + 1) := ⟨_, rfl⟩
  have ho' : U (s + 1) = o + g 3 • U (s - 1) + g 4 • U s := by rw [ho]; exact q
  have Fo : F i s ⬝ᵥ o = F i s ⬝ᵥ U (s + 1) := by
    rw [ho', dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, T.zu i s o3 (s - 1) (.inr (by ring)), T.zu i s o3 s (.inl rfl), smul_zero, smul_zero, add_zero, add_zero]
  have Po : ∀ p ∈ Ω, 0 < p (F i s ⬝ᵥ o) := fun p hp => by
    rw [Fo]; exact T.pu i s o3 (s + 1) (ne_or (fun x => m1 (by linear_combination -x)) (fun x => m2 (by linear_combination -x))) p hp
  have ug : IsUnit (g 2) := H.unit _ fun p hp k => by
    have k1 : F i s ⬝ᵥ o = g 2 * (F i s ⬝ᵥ V (i + 1)) := by
      rw [ho, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, T.zv i s o3 (i - 1) (.inr (by ring)), T.zv i s o3 i (.inl rfl), smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul]
    have := Po p hp
    rw [k1, map_mul, k, zero_mul] at this
    exact lt_irrefl _ this
  have all : ∀ t r, ok t r → ∀ p ∈ Ω, 0 < p (F t r ⬝ᵥ o) := fun t r k p hp => by
    have S := T.side C hp
    have S' := T.swap.side C' hp
    have mV : ∀ l, pp p (V l) ∈ Submodule.span ℝ (Set.range fun l => pp p (V l)) := fun l => Submodule.subset_span ⟨l, rfl⟩
    have mU : ∀ l, pp p (U l) ∈ Submodule.span ℝ (Set.range fun l => pp p (U l)) := fun l => Submodule.subset_span ⟨l, rfl⟩
    have := osign hn hm S S' conn (o := pp p o)
      (by rw [ho, pp_add, pp_add, pp_smul, pp_smul, pp_smul]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _))) (Submodule.smul_mem _ _ (mV _)))
      (by
        have e : pp p o = pp p (U (s + 1)) + (- p (g 3)) • pp p (U (s - 1)) + (- p (g 4)) • pp p (U s) := by
          rw [ho', pp_add, pp_add, pp_smul, pp_smul]; module
        rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (mU _) (Submodule.smul_mem _ _ (mU _))) (Submodule.smul_mem _ _ (mU _)))
      o3 (by have := Po p hp; rw [pp_dot] at this; exact this) t r k
    rw [pp_dot]; exact this
  -- the basis
  let x : Fin 5 → Fin 5 → A := ![o, V (i - 1), V i, U (s - 1), U s]
  have lx : ∀ p ∈ Ω, LinearIndependent ℝ fun k => pp p (x k) := fun p hp => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_five] at hc
    have e0 : c 0 • pp p o + c 1 • pp p (V (i - 1)) + c 2 • pp p (V i) + c 3 • pp p (U (s - 1)) + c 4 • pp p (U s) = 0 := hc
    have e1 : (c 0 * p (g 0) + c 1) • pp p (V (i - 1)) + (c 0 * p (g 1) + c 2) • pp p (V i) + (c 0 * p (g 2)) • pp p (V (i + 1)) + c 3 • pp p (U (s - 1)) + c 4 • pp p (U s) = 0 := by
      rw [ho, pp_add, pp_add, pp_smul, pp_smul, pp_smul] at e0
      linear_combination (norm := module) e0
    obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn hm (T.side C hp) i s o3 o4 e1
    have c0 : c 0 = 0 := (mul_eq_zero.1 a2).resolve_right (ug.map p).ne_zero
    rw [c0, zero_mul, zero_add] at a0 a1
    intro k
    fin_cases k
    · exact c0
    · exact a0
    · exact a1
    · exact a3
    · exact a4
  have ux := unit_li H x lx
  let B : Matrix (Fin 5) (Fin 5) A := (Matrix.of x)ᵀ
  have uB : IsUnit B.det := by rw [Matrix.det_transpose]; exact ux
  have uM : IsUnit (B⁻¹).det := by
    have := Matrix.isUnit_nonsing_inv_det B uB; exact this
  have Mx : ∀ c : Fin 5 → A, B⁻¹ *ᵥ (∑ k, c k • x k) = c := fun c => by
    have : B *ᵥ c = ∑ k, c k • x k := by
      rw [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]; rfl
    rw [← this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ uB, Matrix.one_mulVec]
  obtain ⟨gi, hgi⟩ := ug.exists_left_inv
  have cV : ∀ l, ∃ v0 v1 v2 : A, V l = v0 • o + v1 • V (i - 1) + v2 • V i := fun l => by
    obtain ⟨a, b, c, e⟩ := planeR H hm hn C' T.swap i l
    refine ⟨c * gi, a - c * gi * g 0, b - c * gi * g 1, ?_⟩
    have e' : c • V (i + 1) = (c * gi) • (g 2 • V (i + 1)) := by rw [smul_smul, mul_assoc, hgi, mul_one]
    rw [e, e', show g 2 • V (i + 1) = o - g 0 • V (i - 1) - g 1 • V i by rw [ho]; module]
    module
  have cU : ∀ l, ∃ u0 u1 u2 : A, U l = u0 • o + u1 • U (s - 1) + u2 • U s := fun l => by
    obtain ⟨a, b, c, e⟩ := planeR H hn hm C T s l
    refine ⟨c, a + c * g 3, b + c * g 4, ?_⟩
    rw [e, ho']; module
  choose v0 v1 v2 hv using cV
  choose u0 u1 u2 hu using cU
  have MV : ∀ l, B⁻¹ *ᵥ V l = ![v0 l, v1 l, v2 l, 0, 0] := fun l => by
    rw [← Mx ![v0 l, v1 l, v2 l, 0, 0], Fin.sum_univ_five]
    congr 1
    rw [hv l]; simp [x]
  have MU : ∀ l, B⁻¹ *ᵥ U l = ![u0 l, 0, 0, u1 l, u2 l] := fun l => by
    rw [← Mx ![u0 l, 0, 0, u1 l, u2 l], Fin.sum_univ_five]
    congr 1
    rw [hu l]; simp [x]
  -- the forms in the basis
  let α : ZMod n → ZMod m → Fin 5 → A := fun t r => F t r ᵥ* B
  have αM : ∀ t r, α t r ᵥ* B⁻¹ = F t r := fun t r => by
    show (F t r ᵥ* B) ᵥ* B⁻¹ = F t r
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ uB, Matrix.vecMul_one]
  have α0 : ∀ t r, α t r 0 = F t r ⬝ᵥ o := fun t r => rfl
  have uα : ∀ t r, ok t r → IsUnit (α t r 0) := fun t r k => H.unit _ fun p hp => (all t r k p hp).ne'
  let c : ZMod n → ZMod m → Fin 5 → A := fun t r j => Ring.inverse (α t r 0) * α t r j
  have cα : ∀ t r, ok t r → ∀ j, α t r 0 * c t r j = α t r j := fun t r o j => by
    show α t r 0 * (Ring.inverse (α t r 0) * α t r j) = _
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (uα t r o), one_mul]
  have αd : ∀ t r y, α t r ⬝ᵥ (B⁻¹ *ᵥ y) = F t r ⬝ᵥ y := fun t r y => by rw [Matrix.dotProduct_mulVec, αM]
  have eqV : ∀ t r, ok t r → ∀ l, t = l ∨ t = l + 1 → v0 l + c t r 1 * v1 l + c t r 2 * v2 l = 0 := by
    intro t r k l hl
    have e := αd t r (V l)
    rw [T.zv t r k l hl, MV] at e
    simp only [dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at e
    apply (uα t r k).mul_right_eq_zero.1
    linear_combination e + v1 l * cα t r k 1 + v2 l * cα t r k 2
  have eqU : ∀ t r, ok t r → ∀ l, r = l ∨ r = l + 1 → u0 l + c t r 3 * u1 l + c t r 4 * u2 l = 0 := by
    intro t r k l hl
    have e := αd t r (U l)
    rw [T.zu t r k l hl, MU] at e
    simp only [dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at e
    apply (uα t r k).mul_right_eq_zero.1
    linear_combination e + u1 l * cα t r k 3 + u2 l * cα t r k 4
  choose r0 hr0 _ using fun t => C'.row t 0 0
  choose t0 ht0 _ using fun r => C.row r 0 0
  -- the determinants
  have uV : ∀ t, IsUnit (v1 (t - 1) * v2 t - v2 (t - 1) * v1 t) := fun t => H.unit _ fun p hp z => by
    have S := T.side C hp
    have e1 : pp p (V (t - 1)) = p (v0 (t - 1)) • pp p o + p (v1 (t - 1)) • pp p (V (i - 1)) + p (v2 (t - 1)) • pp p (V i) := by rw [hv (t - 1), pp_add, pp_add, pp_smul, pp_smul, pp_smul]
    have e2 : pp p (V t) = p (v0 t) • pp p o + p (v1 t) • pp p (V (i - 1)) + p (v2 t) • pp p (V i) := by rw [hv t, pp_add, pp_add, pp_smul, pp_smul, pp_smul]
    rw [map_sub, map_mul, map_mul] at z
    have line : ∀ l l' ν : ℝ, l • pp p (V (t - 1)) + l' • pp p (V t) = ν • pp p o → l = 0 ∧ l' = 0 := fun l l' ν e => by
      have k := congrArg (fun y => pp p (F t (r0 t)) ⬝ᵥ y) e
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ← pp_dot, T.zv t _ (hr0 t) (t - 1) (.inr (by ring)), T.zv t _ (hr0 t) t (.inl rfl), map_zero, mul_zero, add_zero] at k
      have ν0 : ν = 0 := (mul_eq_zero.1 k.symm).resolve_right (all t _ (hr0 t) p hp).ne'
      rw [ν0, zero_smul] at e
      obtain ⟨a, b, -⟩ := ind3 (U := fun i => pp p (V i)) hn (T.swap.side C' hp) t (a := l) (b := l') (c := 0) (by rw [zero_smul, add_zero]; exact e)
      exact ⟨a, b⟩
    obtain ⟨a1, a2⟩ := line (p (v1 t)) (- p (v1 (t - 1))) (p (v1 t) * p (v0 (t - 1)) - p (v1 (t - 1)) * p (v0 t)) (by
      rw [e1, e2]
      have : p (v1 t) * p (v2 (t - 1)) - p (v1 (t - 1)) * p (v2 t) = 0 := by linear_combination -z
      linear_combination (norm := module) this • pp p (V i))
    obtain ⟨b1, b2⟩ := line (p (v2 t)) (- p (v2 (t - 1))) (p (v2 t) * p (v0 (t - 1)) - p (v2 (t - 1)) * p (v0 t)) (by
      rw [e1, e2]
      linear_combination (norm := module) z • pp p (V (i - 1)))
    obtain ⟨-, d⟩ := line 0 1 (p (v0 t)) (by rw [e2, a1, b1]; module)
    exact one_ne_zero d
  have uU : ∀ t, IsUnit (u1 (t - 1) * u2 t - u2 (t - 1) * u1 t) := fun t => H.unit _ fun p hp z => by
    have S := T.side C hp
    have e1 : pp p (U (t - 1)) = p (u0 (t - 1)) • pp p o + p (u1 (t - 1)) • pp p (U (s - 1)) + p (u2 (t - 1)) • pp p (U s) := by rw [hu (t - 1), pp_add, pp_add, pp_smul, pp_smul, pp_smul]
    have e2 : pp p (U t) = p (u0 t) • pp p o + p (u1 t) • pp p (U (s - 1)) + p (u2 t) • pp p (U s) := by rw [hu t, pp_add, pp_add, pp_smul, pp_smul, pp_smul]
    rw [map_sub, map_mul, map_mul] at z
    have line : ∀ l l' ν : ℝ, l • pp p (U (t - 1)) + l' • pp p (U t) = ν • pp p o → l = 0 ∧ l' = 0 := fun l l' ν e => by
      have k := congrArg (fun y => pp p (F (t0 t) t) ⬝ᵥ y) e
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ← pp_dot, T.zu _ t (ht0 t) (t - 1) (.inr (by ring)), T.zu _ t (ht0 t) t (.inl rfl), map_zero, mul_zero, add_zero] at k
      have ν0 : ν = 0 := (mul_eq_zero.1 k.symm).resolve_right (all _ t (ht0 t) p hp).ne'
      rw [ν0, zero_smul] at e
      obtain ⟨a, b, -⟩ := ind3 hm S t (a := l) (b := l') (c := 0) (by rw [zero_smul, add_zero]; exact e)
      exact ⟨a, b⟩
    obtain ⟨a1, a2⟩ := line (p (u1 t)) (- p (u1 (t - 1))) (p (u1 t) * p (u0 (t - 1)) - p (u1 (t - 1)) * p (u0 t)) (by
      rw [e1, e2]
      have : p (u1 t) * p (u2 (t - 1)) - p (u1 (t - 1)) * p (u2 t) = 0 := by linear_combination -z
      linear_combination (norm := module) this • pp p (U s))
    obtain ⟨b1, b2⟩ := line (p (u2 t)) (- p (u2 (t - 1))) (p (u2 t) * p (u0 (t - 1)) - p (u2 (t - 1)) * p (u0 t)) (by
      rw [e1, e2]
      linear_combination (norm := module) z • pp p (U (s - 1)))
    obtain ⟨-, d⟩ := line 0 1 (p (u0 t)) (by rw [e2, a1, b1]; module)
    exact one_ne_zero d
  have ca : ∀ t r, ok t r → c t r 1 = c t (r0 t) 1 ∧ c t r 2 = c t (r0 t) 2 := fun t r o =>
    two_eqR (uV t) (eqV t r o (t - 1) (.inr (by ring))) (eqV t r o t (.inl rfl)) (eqV t _ (hr0 t) (t - 1) (.inr (by ring))) (eqV t _ (hr0 t) t (.inl rfl))
  have cb : ∀ t r, ok t r → c t r 3 = c (t0 r) r 3 ∧ c t r 4 = c (t0 r) r 4 := fun t r o =>
    two_eqR (uU r) (eqU t r o (r - 1) (.inr (by ring))) (eqU t r o r (.inl rfl)) (eqU _ r (ht0 r) (r - 1) (.inr (by ring))) (eqU _ r (ht0 r) r (.inl rfl))
  refine ⟨B⁻¹, fun t => (c t (r0 t) 1, c t (r0 t) 2), fun r => (c (t0 r) r 3, c (t0 r) r 4), fun t r => α t r 0, uM, fun l => ?_, fun l => ?_, fun t r o => ⟨all t r o, ?_⟩⟩
  · rw [MV]; exact ⟨rfl, rfl⟩
  · rw [MU]; exact ⟨rfl, rfl⟩
  · rw [← αM t r, ← Matrix.smul_vecMul]
    congr 1
    funext j
    have e1 := cα t r o 1; have e2 := cα t r o 2; have e3 := cα t r o 3; have e4 := cα t r o 4
    rw [(ca t r o).1] at e1; rw [(ca t r o).2] at e2; rw [(cb t r o).1] at e3; rw [(cb t r o).2] at e4
    fin_cases j
    · simp [tPR]
    · exact e1.symm
    · exact e2.symm
    · exact e3.symm
    · exact e4.symm

end table

end PT4.PrintedJ
