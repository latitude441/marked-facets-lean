/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.BasicSquare

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Appendix, first section: the names and the square equation

PRINTED (after Step A.a): "We replace the second equation in (A.1) by one that a single cap can express. Add names c₁, …, c₆ with c₁+c₁=c₂, c₂+c₂=c₃, c₂+c₃=c₄, c₁+c₄=c₅, c₃+c₃=c₆, c₅+c₅=c₂+1. All are multiples of c₁ and 14c₁=2c₁+1. So they are 1/12, 1/6, 1/3, 1/2, 7/12, 2/3. For each equation 2(x'+3)=(x+2)² add seven names with ς+c₂=x, ϱ+ς=c₆, x'+x'=h₁+1, h₂+x=h₁+1, h₂+h₂=h₃, h₃+h₂=h₄+1, c₁+h₄=χ. So ς=x-1/6, ϱ=5/6-x and χ=6x'-3x-11/12. At x=2/3 the values of (ς,ϱ,h₁,h₂,h₃,h₄,χ) are (1/2,1/6,1/9,4/9,8/9,1/3,5/12). For x=2/3+a with |a|<1/1000 we have χ=5/12+13a+3a², so all values are in (0,1) and (A.2) |ς-1/2|<1/1000, |χ-5/12|<14/1000. With these names the equation 2(x'+3)=(x+2)² is equivalent to (A.3) (2+ς)²+(-2+ϱ)²=(14+χ)(ς+ϱ), because the left side is 2x²+6x+85/18, the right side is 4x'-2x+157/18, and the difference is 4(½(x+2)²-3-x'). Let x₁,…,x_n̄ be all names, and let Σ be the system of the sum equations and of the equations (A.3). Its solutions in (0,1)^n̄ are the points x(y), y ∈ S."

HAND PROOF. The sums give c₁ = 1/12 and then the other constants, and in turn ς, ϱ, h₁ = 2x'-1, h₂ = 2x'-x, h₃ = 4x'-2x, h₄ = 6x'-3x-1, χ. With these values the difference of the two sides of (A.3) is 4(½(x+2)²-3-x'). If the old equation holds and x = 2/3+a, then x' = 5/9+8a/3+a²/2, and all seven values are polynomials in a that are in (0,1) for |a| < 1/1000. So a solution of the old system in (0,1) has exactly one extension to a solution of Σ in (0,1), and each solution of Σ is such an extension. The new names are rational affine functions of the old ones, so they are regular on S.

FIDELITY. The old system is the one of Step A.a (`PL.M1.st_basic`): sums x_i+x_j=x_l+g and pairs (i,j) with 2(x_j+3)=(x_i+2)²; `Solutions L Q` are its solutions in (0,1)^n. No name with the value 1-x is assumed. All names are `AllNames n Q`: the old ones, six constants, and seven for each equation of the second kind, in the printed order. `Sums L Q x` are the sum equations, `Square Q x r` is (A.3) for the equation r. `constants`, `new_names`: the printed values, for all real solutions of the sums. `square_identity`, `square_iff`: the reason and the equivalence, for all real solutions of the sums. `values_near`: the values at 2/3, the formula for χ, the bounds. `square_solutions`: the solutions of Σ in (0,1) are in bijection with the old ones by forgetting the new names; hypothesis: |x-2/3|<1/1000 in each equation of the second form, which is the last clause of Step A.a. `basic_square_system`: the last printed sentence, for each basic set and all f₁, …, f_s as in Step A.a, with no other hypothesis.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `constants`, `square_identity`, `square_iff`, `values_near`, `extend_sums`, `extend_old` SAME. `new_names` STRONGER: the values of all seven added names; the print has three of them.
* `square_solutions` SAME; its hypothesis |x - 2/3| < 1/1000 is the printed conclusion of Step A.a. `basic_square_system` SAME; the empty set is allowed too.
-/

open MvPolynomial PT4.Ari PL.M1

namespace MarkedFacets.Remarks

/-- All names: the old names, `c₁, …, c₆`, and `(ς, ϱ, h₁, h₂, h₃, h₄, χ)` for each equation of the second form. -/
abbrev AllNames (n : ℕ) (Q : List (Fin n × Fin n)) : Type := Fin n ⊕ Fin 6 ⊕ Fin Q.length × Fin 7

section
variable {n : ℕ} (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n))

/-- the old name -/
def old (x : AllNames n Q → ℝ) (i : Fin n) : ℝ := x (.inl i)
/-- the constant `c_(i+1)` -/
def con (x : AllNames n Q → ℝ) (i : Fin 6) : ℝ := x (.inr (.inl i))
/-- the new name number `i` of the equation `r` -/
def new (x : AllNames n Q → ℝ) (r : Fin Q.length) (i : Fin 7) : ℝ := x (.inr (.inr (r, i)))

/-- The sum equations: the old ones, the six for the constants, and the seven for each equation `2(x'+3) = (x+2)²`. -/
structure Sums (x : AllNames n Q → ℝ) : Prop where
  ol : ∀ r ∈ L, old Q x r.1 + old Q x r.2.1 = old Q x r.2.2.1 + (r.2.2.2 : ℝ)
  co : con Q x 0 + con Q x 0 = con Q x 1 ∧ con Q x 1 + con Q x 1 = con Q x 2 ∧ con Q x 1 + con Q x 2 = con Q x 3 ∧ con Q x 0 + con Q x 3 = con Q x 4 ∧ con Q x 2 + con Q x 2 = con Q x 5 ∧ con Q x 4 + con Q x 4 = con Q x 1 + 1
  ne : ∀ r, new Q x r 0 + con Q x 1 = old Q x (Q.get r).1 ∧ new Q x r 1 + new Q x r 0 = con Q x 5 ∧ old Q x (Q.get r).2 + old Q x (Q.get r).2 = new Q x r 2 + 1 ∧
    new Q x r 3 + old Q x (Q.get r).1 = new Q x r 2 + 1 ∧ new Q x r 3 + new Q x r 3 = new Q x r 4 ∧ new Q x r 4 + new Q x r 3 = new Q x r 5 + 1 ∧ con Q x 0 + new Q x r 5 = new Q x r 6

/-- (A.3) `(2+ς)² + (-2+ϱ)² = (14+χ)(ς+ϱ)` for the equation `r` -/
def Square (x : AllNames n Q → ℝ) (r : Fin Q.length) : Prop := (2 + new Q x r 0) ^ 2 + (-2 + new Q x r 1) ^ 2 = (14 + new Q x r 6) * (new Q x r 0 + new Q x r 1)

/-- The solutions of the system `Σ` in the open cube. -/
def SquareSolutions : Set (AllNames n Q → ℝ) := {x | (∀ i, 0 < x i ∧ x i < 1) ∧ Sums L Q x ∧ ∀ r, Square Q x r}

variable {L Q} {x : AllNames n Q → ℝ}

/-- "So they are 1/12, 1/6, 1/3, 1/2, 7/12, 2/3." -/
theorem constants (h : Sums L Q x) : con Q x 0 = 1 / 12 ∧ con Q x 1 = 1 / 6 ∧ con Q x 2 = 1 / 3 ∧ con Q x 3 = 1 / 2 ∧ con Q x 4 = 7 / 12 ∧ con Q x 5 = 2 / 3 := by
  obtain ⟨a, b, c, d, e, f⟩ := h.co
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- "So `ς = x - 1/6`, `ϱ = 5/6 - x` and `χ = 6x' - 3x - 11/12`", with the values of `h₁, …, h₄`. -/
theorem new_names (h : Sums L Q x) (r : Fin Q.length) :
    let p := old Q x (Q.get r).1; let q := old Q x (Q.get r).2
    new Q x r 0 = p - 1 / 6 ∧ new Q x r 1 = 5 / 6 - p ∧ new Q x r 2 = 2 * q - 1 ∧ new Q x r 3 = 2 * q - p ∧ new Q x r 4 = 4 * q - 2 * p ∧ new Q x r 5 = 6 * q - 3 * p - 1 ∧ new Q x r 6 = 6 * q - 3 * p - 11 / 12 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := constants h
  obtain ⟨a, b, c, d, e, f, g⟩ := h.ne r
  intro p q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- "The left side is `2x² + 6x + 85/18`, the right side is `4x' - 2x + 157/18`, and the difference is `4(½(x+2)² - 3 - x')`." -/
theorem square_identity (h : Sums L Q x) (r : Fin Q.length) :
    let p := old Q x (Q.get r).1; let q := old Q x (Q.get r).2
    (2 + new Q x r 0) ^ 2 + (-2 + new Q x r 1) ^ 2 = 2 * p ^ 2 + 6 * p + 85 / 18 ∧ (14 + new Q x r 6) * (new Q x r 0 + new Q x r 1) = 4 * q - 2 * p + 157 / 18 ∧
      (2 * p ^ 2 + 6 * p + 85 / 18) - (4 * q - 2 * p + 157 / 18) = 4 * (1 / 2 * (p + 2) ^ 2 - 3 - q) := by
  obtain ⟨a, b, -, -, -, -, g⟩ := new_names h r
  intro p q
  refine ⟨?_, ?_, ?_⟩
  · rw [a, b]; ring
  · rw [a, b, g]; ring
  · ring

/-- "With these names the equation `2(x'+3) = (x+2)²` is equivalent to (A.3)." -/
theorem square_iff (h : Sums L Q x) (r : Fin Q.length) : 2 * (old Q x (Q.get r).2 + 3) = (old Q x (Q.get r).1 + 2) ^ 2 ↔ Square Q x r := by
  obtain ⟨a, b, c⟩ := square_identity h r
  unfold Square
  rw [a, b]
  constructor <;> intro k <;> linarith

/-- The values at `x = 2/3`; for `x = 2/3 + a`, `|a| < 1/1000`: `χ = 5/12 + 13a + 3a²`, all values are in `(0,1)`, and (A.2). -/
theorem values_near (h : Sums L Q x) (r : Fin Q.length) (e : 2 * (old Q x (Q.get r).2 + 3) = (old Q x (Q.get r).1 + 2) ^ 2) :
    (old Q x (Q.get r).1 = 2 / 3 → new Q x r 0 = 1 / 2 ∧ new Q x r 1 = 1 / 6 ∧ new Q x r 2 = 1 / 9 ∧ new Q x r 3 = 4 / 9 ∧ new Q x r 4 = 8 / 9 ∧ new Q x r 5 = 1 / 3 ∧ new Q x r 6 = 5 / 12) ∧
    (∀ a, old Q x (Q.get r).1 = 2 / 3 + a → new Q x r 6 = 5 / 12 + 13 * a + 3 * a ^ 2) ∧
    (|old Q x (Q.get r).1 - 2 / 3| < 1 / 1000 → (∀ i, 0 < new Q x r i ∧ new Q x r i < 1) ∧ |new Q x r 0 - 1 / 2| < 1 / 1000 ∧ |new Q x r 6 - 5 / 12| < 14 / 1000) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := new_names h r
  generalize old Q x (Q.get r).1 = p at *
  have q0 : old Q x (Q.get r).2 = (p + 2) ^ 2 / 2 - 3 := by linarith
  rw [q0] at a2 a3 a4 a5 a6
  refine ⟨fun k => ?_, fun a k => ?_, fun k => ?_⟩
  · rw [a0, a1, a2, a3, a4, a5, a6, k]; norm_num
  · rw [a6, k]; ring
  · obtain ⟨n1, n2⟩ := abs_lt.1 k
    have m := mul_pos (by linarith : 0 < p - 2 / 3 + 1 / 1000) (by linarith : 0 < 1 / 1000 - (p - 2 / 3))
    refine ⟨fun i => ?_, by rw [a0]; rw [show p - 1 / 6 - 1 / 2 = p - 2 / 3 by ring]; exact k, by rw [a6, abs_lt]; constructor <;> nlinarith [sq_nonneg (p - 2 / 3)]⟩
    fin_cases i
    · show 0 < new Q x r 0 ∧ new Q x r 0 < 1; rw [a0]; constructor <;> linarith
    · show 0 < new Q x r 1 ∧ new Q x r 1 < 1; rw [a1]; constructor <;> linarith
    · show 0 < new Q x r 2 ∧ new Q x r 2 < 1; rw [a2]; constructor <;> nlinarith [sq_nonneg (p - 2 / 3)]
    · show 0 < new Q x r 3 ∧ new Q x r 3 < 1; rw [a3]; constructor <;> nlinarith [sq_nonneg (p - 2 / 3)]
    · show 0 < new Q x r 4 ∧ new Q x r 4 < 1; rw [a4]; constructor <;> nlinarith [sq_nonneg (p - 2 / 3)]
    · show 0 < new Q x r 5 ∧ new Q x r 5 < 1; rw [a5]; constructor <;> nlinarith [sq_nonneg (p - 2 / 3)]
    · show 0 < new Q x r 6 ∧ new Q x r 6 < 1; rw [a6]; constructor <;> nlinarith [sq_nonneg (p - 2 / 3)]

variable (Q) in
/-- The extension of the values of the old names. -/
noncomputable def extend (v : Fin n → ℝ) : AllNames n Q → ℝ
  | .inl i => v i
  | .inr (.inl i) => (![1 / 12, 1 / 6, 1 / 3, 1 / 2, 7 / 12, 2 / 3] : Fin 6 → ℝ) i
  | .inr (.inr (r, i)) => (![v (Q.get r).1 - 1 / 6, 5 / 6 - v (Q.get r).1, 2 * v (Q.get r).2 - 1, 2 * v (Q.get r).2 - v (Q.get r).1, 4 * v (Q.get r).2 - 2 * v (Q.get r).1, 6 * v (Q.get r).2 - 3 * v (Q.get r).1 - 1, 6 * v (Q.get r).2 - 3 * v (Q.get r).1 - 11 / 12] : Fin 7 → ℝ) i

theorem extend_sums {v : Fin n → ℝ} (h : ∀ r ∈ L, v r.1 + v r.2.1 = v r.2.2.1 + (r.2.2.2 : ℝ)) : Sums L Q (extend Q v) := by
  refine ⟨h, ?_, fun r => ?_⟩
  · simp only [con, extend]; norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [con, new, old, extend] <;> simp [Matrix.cons_val] <;> ring

theorem extend_old (h : Sums L Q x) : extend Q (old Q x) = x := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := constants h
  funext i
  rcases i with i | i | ⟨r, i⟩
  · rfl
  · fin_cases i
    exacts [c1.symm, c2.symm, c3.symm, c4.symm, c5.symm, c6.symm]
  · obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := new_names h r
    fin_cases i
    exacts [a0.symm, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm]

/-- The solutions of `Σ` in the open cube are the solutions of the old system, each with its values of the new names. -/
theorem square_solutions (near : ∀ v ∈ Solutions L Q, ∀ r ∈ Q, |v r.1 - 2 / 3| < 1 / 1000) :
    Set.BijOn (extend Q) (Solutions L Q) (SquareSolutions L Q) ∧ Set.BijOn (old Q) (SquareSolutions L Q) (Solutions L Q) ∧ Set.InvOn (old Q) (extend Q) (Solutions L Q) (SquareSolutions L Q) := by
  have m1 : Set.MapsTo (extend Q) (Solutions L Q) (SquareSolutions L Q) := fun v hv => by
    have s : Sums L Q (extend Q v) := extend_sums hv.2.1
    have sq : ∀ r : Fin Q.length, 2 * (v (Q.get r).2 + 3) = (v (Q.get r).1 + 2) ^ 2 := fun r => hv.2.2 _ (List.get_mem Q r)
    refine ⟨fun i => ?_, s, fun r => (square_iff s r).1 (sq r)⟩
    rcases i with i | i | ⟨r, i⟩
    · exact hv.1 i
    · fin_cases i <;> simp [extend, Matrix.cons_val] <;> norm_num
    · exact ((values_near s r (sq r)).2.2 (near v hv _ (List.get_mem Q r))).1 i
  have m2 : Set.MapsTo (old Q) (SquareSolutions L Q) (Solutions L Q) := fun x hx => by
    refine ⟨fun i => hx.1 _, hx.2.1.ol, fun r hr => ?_⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hr
    exact (square_iff hx.2.1 i).2 (hx.2.2 i)
  have i1 : Set.InvOn (old Q) (extend Q) (Solutions L Q) (SquareSolutions L Q) := ⟨fun v _ => rfl, fun x hx => extend_old hx.2.1⟩
  exact ⟨i1.bijOn m1 m2, i1.symm.bijOn m2 m1, i1⟩

end

/-- **"Its solutions in `(0,1)^n̄` are the points `x(y)`, `y ∈ S`."** Step A.a with the equations (A.3) in place of the squares: for each basic set `S` and all regular `f₁, …, f_s` on `S` with values in `(0,1)` there is a system `Σ` as printed, and a bijection of `S` with its solutions, regular in both directions, such that each `f_l` is a coordinate; and (A.2) holds at each solution. -/
theorem basic_square_system {s k : Type*} [Fintype s] [Fintype k] (E H : Finset (MvPolynomial s ℚ)) (f : k → (s → ℝ) → ℝ) (hf : ∀ l, IsReg (Basic E H) (f l)) (h01 : ∀ l, ∀ y ∈ Basic E H, 0 < f l y ∧ f l y < 1) :
    ∃ (n : ℕ) (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) (X : (s → ℝ) → AllNames n Q → ℝ) (Y : (AllNames n Q → ℝ) → s → ℝ),
      (∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1) ∧
      Set.BijOn X (Basic E H) (SquareSolutions L Q) ∧ Set.InvOn Y X (Basic E H) (SquareSolutions L Q) ∧
      (∀ i, IsReg (Basic E H) fun y => X y i) ∧ (∀ j, IsReg (SquareSolutions L Q) fun x => Y x j) ∧
      (∀ l, ∃ i, ∀ y ∈ Basic E H, f l y = X y (.inl i)) ∧
      ∀ x ∈ SquareSolutions L Q, ∀ r, |new Q x r 0 - 1 / 2| < 1 / 1000 ∧ |new Q x r 6 - 5 / 12| < 14 / 1000 := by
  obtain ⟨n, L, Q, X, Y, g, b, i, rX, rY, hl, near⟩ := st_basic E H f hf h01
  obtain ⟨b1, b2, i1⟩ := square_solutions near
  refine ⟨n, L, Q, fun y => extend Q (X y), fun x => Y (old Q x), g, b1.comp b, ?_, fun j => ?_, fun j => ?_, hl, fun x hx r => ?_⟩
  · refine ⟨fun y hy => i.1 hy, fun x hx => ?_⟩
    show extend Q (X (Y (old Q x))) = x
    rw [i.2 (b2.mapsTo hx)]; exact i1.2 hx
  · have c := fun a : ℚ => isReg_const (S := Basic E H) a
    rcases j with j | j | ⟨r, j⟩
    · exact rX j
    · fin_cases j
      · exact (c (1 / 12)).congr fun _ _ => by simp [extend]
      · exact (c (1 / 6)).congr fun _ _ => by simp [extend]
      · exact (c (1 / 3)).congr fun _ _ => by simp [extend]
      · exact (c (1 / 2)).congr fun _ _ => by simp [extend]
      · exact (c (7 / 12)).congr fun _ _ => by simp [extend, Matrix.cons_val]
      · exact (c (2 / 3)).congr fun _ _ => by simp [extend, Matrix.cons_val]
    · have p := rX (Q.get r).1; have q := rX (Q.get r).2
      have af : ∀ a b e : ℚ, IsReg (Basic E H) fun y => (a : ℝ) * X y (Q.get r).2 + (b : ℝ) * X y (Q.get r).1 + (e : ℝ) := fun a b e => (((c a).mul q).add ((c b).mul p)).add (c e)
      fin_cases j
      · exact (af 0 1 (-1 / 6)).congr fun _ _ => by simp [extend]; ring
      · exact (af 0 (-1) (5 / 6)).congr fun _ _ => by simp [extend]; ring
      · exact (af 2 0 (-1)).congr fun _ _ => by simp [extend]; ring
      · exact (af 2 (-1) 0).congr fun _ _ => by simp [extend]; ring
      · exact (af 4 (-2) 0).congr fun _ _ => by simp [extend, Matrix.cons_val]; ring
      · exact (af 6 (-3) (-1)).congr fun _ _ => by simp [extend, Matrix.cons_val]; ring
      · exact (af 6 (-3) (-11 / 12)).congr fun _ _ => by simp [extend, Matrix.cons_val]; ring
  · obtain ⟨p, q, h⟩ := rY j
    refine ⟨rename Sum.inl p, rename Sum.inl q, fun x hx => ?_⟩
    rw [ev_rename', ev_rename']
    exact h _ (b2.mapsTo hx)
  · have hv := b2.mapsTo hx
    have m := List.get_mem Q r
    exact ((values_near hx.2.1 r (hv.2.2 _ m)).2.2 (near _ hv _ m)).2

end MarkedFacets.Remarks
