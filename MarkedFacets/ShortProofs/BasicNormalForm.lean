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
# Hand proof and fidelity statement

=== HAND PROOF
Statement. S is a basic set and f_1, …, f_s are regular functions on S with values in (0, 1). There are finitely many names, equations x_i + x_j = x_l
+ g with g ∈ {0, 1} and 2(x_j + 3) = (x_i + 2)², and a bijection from S to the set of all solutions in (0, 1)^n, regular in both directions, such that
each f_l is one of the coordinates and |x_i - 2/3| < 1/1000 in each equation of the second form.

Coordinates in (0, 1). Adjoin z_l = f_l(y) by cross-multiplication. Replace y by t = 1/(2 + |y|²) and u_i = 1/2 + t y_i. As 2|y_i| < 2 + |y|², all
these numbers are in (0, 1). This is a bijection onto the solutions of 2t² + Σ (u_i - 1/2)² = t, with the inverse y_i = (u_i - 1/2)/t: from this
equation t(2 + |y|²) = 1. Put this into all equations and inequalities and clear the powers of t, which is positive.

Inequalities. Replace each P > 0 by P = M w with a new name w ∈ (0, 1), where M is an integer larger than the sum of the absolute values of the
coefficients of P, so |P| < M on the cube.

Products. Compute each monomial by successive products of names. What is left are products w = uv and affine equations with rational coefficients.

Affine equations. The sums a + a = b, b + b = a + 1 force a = 1/3, and so 1 = 3a. Clear the denominators, replace 1 by 3a, and move all negative terms
to the other side. So each equation says that two sums of names are equal. Divide every summand by an integer larger than the number of the terms; the
quotient is a new name, and it is fixed by adding it to itself until the summand is reached. Then all partial sums are in (0, 1). Add up both sums
step by step, and let the last step of both give the same name.

Products by squares. Put Q(x) = (x + 2)²/2 - 3, c = 2/3 and h = 1/3000. The second-order difference of a quadratic polynomial gives Q(c + h(u + v)) -
Q(c + hu) - Q(c + hv) + Q(c) = h²uv. So w = uv is equivalent to an affine equation between w and the four values of Q. The four arguments are named by
affine equations, and the values by equations 2(x_j + 3) = (x_i + 2)². The arguments are in [c, c + 1/1000), so |x_i - 2/3| < 1/1000, and the values
are in (0, 1).

All new names are determined by the old ones, and they are regular functions of them. So the bijection is regular in both directions.

=== STATEMENTS
* st_basic : for a basic set in R^s given by finite sets E (equations) and H (strict inequalities) of rational polynomials, and finitely many regular
  functions with values in (0, 1) on it, there are n, a list L of equations x_i + x_j = x_l + g with g ∈ {0, 1}, a list Q of the square equations, and
  maps X, Y with the statement above: X is a bijection onto `Solutions L Q`, the set of all solutions in (0, 1)^n, with inverse Y; both are regular;
  each f_l is a coordinate of X; and |x_i - 2/3| < 1/1000 in each square equation, for each solution. `IsReg` is one quotient of two rational
  polynomials whose denominator has no zero on the set. This is the statement of the paper without a difference. In the proof the integer M is any
  bound of |P| on the cube, and the scaling of the affine equations is done summand by summand.
-/

open MvPolynomial PT4.Ari
open PL.M1

namespace MarkedFacetsShort.BasicNormalForm

@[simp] theorem ev_nat {ι : Type*} (z : ι → ℝ) (n : ℕ) : ev z (n : MvPolynomial ι ℚ) = n := by simp [ev]
@[simp] theorem ev_ofNat {ι : Type*} (z : ι → ℝ) (n : ℕ) [n.AtLeastTwo] : ev z (OfNat.ofNat n : MvPolynomial ι ℚ) = OfNat.ofNat n := by simp [ev]

section programs

variable {ι : Type*} {ν κ : Type}

/-- the open unit cube of the free names -/
def Cu (ι : Type*) : Set (ι → ℝ) := {z | ∀ i, 0 < z i ∧ z i < 1}

/-- the equations `x_i + x_j = x_l + g` -/
def Lin (x : ν → ℝ) (L : List (ν × ν × ν × ℕ)) : Prop := ∀ r ∈ L, x r.1 + x r.2.1 = x r.2.2.1 + (r.2.2.2 : ℝ)

/-- the equations `2 (x_j + 3) = (x_i + 2)^2` -/
def Sqr (x : ν → ℝ) (Q : List (ν × ν)) : Prop := ∀ r ∈ Q, 2 * (x r.2 + 3) = (x r.1 + 2) ^ 2

/-- names with their values as polynomials in the free names; the equations force these values -/
structure Prog (X : ν → MvPolynomial ι ℚ) (e : ι → ν) (L : List (ν × ν × ν × ℕ)) (Q : List (ν × ν)) : Prop where
  g01 : ∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1
  pos : ∀ z ∈ Cu ι, ∀ j, 0 < ev z (X j) ∧ ev z (X j) < 1
  lin : ∀ z ∈ Cu ι, Lin (fun j => ev z (X j)) L
  sq : ∀ z ∈ Cu ι, Sqr (fun j => ev z (X j)) Q
  near : ∀ z ∈ Cu ι, ∀ r ∈ Q, |ev z (X r.1) - 2 / 3| < 1 / 1000
  coord : ∀ i, X (e i) = MvPolynomial.X i
  uniq : ∀ x : ν → ℝ, (fun i => x (e i)) ∈ Cu ι → Lin x L → Sqr x Q → ∀ j, x j = ev (fun i => x (e i)) (X j)

/-- add names whose values are forced by new equations -/
theorem Prog.ext {X : ν → MvPolynomial ι ℚ} {e : ι → ν} {L Q} (P : Prog X e L Q) (R : κ → MvPolynomial ι ℚ) (L2 : List ((ν ⊕ κ) × (ν ⊕ κ) × (ν ⊕ κ) × ℕ)) (Q2 : List ((ν ⊕ κ) × (ν ⊕ κ)))
    (h0 : ∀ r ∈ L2, r.2.2.2 = 0 ∨ r.2.2.2 = 1) (h1 : ∀ z ∈ Cu ι, ∀ k, 0 < ev z (R k) ∧ ev z (R k) < 1) (h2 : ∀ z ∈ Cu ι, Lin (fun j => ev z (Sum.elim X R j)) L2)
    (h3 : ∀ z ∈ Cu ι, Sqr (fun j => ev z (Sum.elim X R j)) Q2) (h4 : ∀ z ∈ Cu ι, ∀ r ∈ Q2, |ev z (Sum.elim X R r.1) - 2 / 3| < 1 / 1000)
    (h5 : ∀ z ∈ Cu ι, ∀ x : ν ⊕ κ → ℝ, (∀ j, x (.inl j) = ev z (X j)) → Lin x L2 → Sqr x Q2 → ∀ k, x (.inr k) = ev z (R k)) :
    Prog (Sum.elim X R) (fun i => .inl (e i)) (L.map (fun r => (.inl r.1, .inl r.2.1, .inl r.2.2.1, r.2.2.2)) ++ L2) (Q.map (fun r => (.inl r.1, .inl r.2)) ++ Q2) := by
  have la : ∀ x : ν ⊕ κ → ℝ, Lin x (L.map (fun r => (.inl r.1, .inl r.2.1, .inl r.2.2.1, r.2.2.2)) ++ L2) ↔ Lin (fun j => x (.inl j)) L ∧ Lin x L2 := fun x => by
    simp only [Lin, List.mem_append, List.mem_map]
    exact ⟨fun h => ⟨fun r hr => h _ (.inl ⟨r, hr, rfl⟩), fun r hr => h r (.inr hr)⟩, by rintro ⟨h, h'⟩ _ (⟨r, hr, rfl⟩ | hr); exacts [h r hr, h' _ hr]⟩
  have qa : ∀ x : ν ⊕ κ → ℝ, Sqr x (Q.map (fun r => (.inl r.1, .inl r.2)) ++ Q2) ↔ Sqr (fun j => x (.inl j)) Q ∧ Sqr x Q2 := fun x => by
    simp only [Sqr, List.mem_append, List.mem_map]
    exact ⟨fun h => ⟨fun r hr => h _ (.inl ⟨r, hr, rfl⟩), fun r hr => h r (.inr hr)⟩, by rintro ⟨h, h'⟩ _ (⟨r, hr, rfl⟩ | hr); exacts [h r hr, h' _ hr]⟩
  refine ⟨fun r hr => ?_, fun z hz j => ?_, fun z hz => (la _).2 ⟨P.lin z hz, h2 z hz⟩, fun z hz => (qa _).2 ⟨P.sq z hz, h3 z hz⟩, fun z hz r hr => ?_, P.coord, fun x hx hl hq j => ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr; exact P.g01 r hr'
    · exact h0 r hr
  · rcases j with j | k; exacts [P.pos z hz j, h1 z hz k]
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr; exact P.near z hz r hr'
    · exact h4 z hz r hr
  · have u := P.uniq (fun j => x (.inl j)) hx ((la x).1 hl).1 ((qa x).1 hq).1
    rcases j with j | k
    · exact u j
    · exact h5 _ hx x u ((la x).1 hl).2 ((qa x).1 hq).2 k

/-- the polynomials of the set F are values of names -/
def Good (F : Set (MvPolynomial ι ℚ)) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (X : ν → MvPolynomial ι ℚ) (e : ι → ν) (L : List (ν × ν × ν × ℕ)) (Q : List (ν × ν)), Prog X e L Q ∧ ∀ p ∈ F, ∃ j, X j = p

theorem Good.mono {F F' : Set (MvPolynomial ι ℚ)} (h : Good F) (s : F' ⊆ F) : Good F' := by
  obtain ⟨ν, i, X, e, L, Q, P, c⟩ := h; exact ⟨ν, i, X, e, L, Q, P, fun p hp => c p (s hp)⟩

/-- p can be adjoined whenever the polynomials of F0 are there -/
def Ad (F0 : Set (MvPolynomial ι ℚ)) (p : MvPolynomial ι ℚ) : Prop := ∀ F, F0 ⊆ F → Good F → Good (insert p F)

theorem Ad.trans {F0 : Set (MvPolynomial ι ℚ)} {p q} (h1 : Ad F0 p) (h2 : Ad (insert p F0) q) : Ad F0 q := fun F hF G =>
  (h2 (insert p F) (Set.insert_subset_insert hF) (h1 F hF G)).mono (Set.insert_subset_insert (Set.subset_insert _ _))

theorem Ad.of_mem {F0 : Set (MvPolynomial ι ℚ)} {p} (h : p ∈ F0) : Ad F0 p := fun F hF G => G.mono (Set.insert_subset (hF h) le_rfl)

theorem Ad.up {F0 F1 : Set (MvPolynomial ι ℚ)} {p} (h : Ad F0 p) (s : F0 ⊆ F1) : Ad F1 p := fun F hF G => h F (s.trans hF) G

/-- one new name, from two names p, q: r = p + q - g -/
theorem Ad.add {F0 : Set (MvPolynomial ι ℚ)} {p q r} (hp : p ∈ F0) (hq : q ∈ F0) {g : ℕ} (hg : g = 0 ∨ g = 1) (h : ∀ z ∈ Cu ι, (0 < ev z r ∧ ev z r < 1) ∧ ev z p + ev z q = ev z r + g) : Ad F0 r := by
  rintro F hF ⟨ν, i, X, e, L, Q, P, c⟩
  obtain ⟨jp, rfl⟩ := c p (hF hp); obtain ⟨jq, rfl⟩ := c q (hF hq)
  refine ⟨ν ⊕ Unit, inferInstance, _, _, _, _, P.ext (fun _ => r) [(.inl jp, .inl jq, .inr (), g)] [] (by simpa using hg) (fun z hz _ => (h z hz).1) (fun z hz => by simpa [Lin] using (h z hz).2) (fun z hz => by simp [Sqr]) (fun z hz => by simp) (fun z hz x hx hl _ k => ?_), ?_⟩
  · have := hl _ (List.mem_singleton_self _); simp only [hx] at this; linarith [(h z hz).2]
  · rintro s (rfl | hs)
    · exact ⟨.inr (), rfl⟩
    · obtain ⟨j, hj⟩ := c s hs; exact ⟨.inl j, hj⟩

/-- one new name, transposed: r + q = p + g -/
theorem Ad.sub {F0 : Set (MvPolynomial ι ℚ)} {p q r} (hp : p ∈ F0) (hq : q ∈ F0) (h : ∀ z ∈ Cu ι, (0 < ev z r ∧ ev z r < 1) ∧ ev z r + ev z q = ev z p) : Ad F0 r := by
  rintro F hF ⟨ν, i, X, e, L, Q, P, c⟩
  obtain ⟨jp, rfl⟩ := c p (hF hp); obtain ⟨jq, rfl⟩ := c q (hF hq)
  refine ⟨ν ⊕ Unit, inferInstance, _, _, _, _, P.ext (fun _ => r) [(.inr (), .inl jq, .inl jp, 0)] [] (by simp) (fun z hz _ => (h z hz).1) (fun z hz => by simpa [Lin] using (h z hz).2) (fun z hz => by simp [Sqr]) (fun z hz => by simp) (fun z hz x hx hl _ k => ?_), ?_⟩
  · have := hl _ (List.mem_singleton_self _); simp only [hx, Nat.cast_zero] at this; linarith [(h z hz).2]
  · rintro s (rfl | hs)
    · exact ⟨.inr (), rfl⟩
    · obtain ⟨j, hj⟩ := c s hs; exact ⟨.inl j, hj⟩

/-- one new name by a square equation -/
theorem Ad.sqr {F0 : Set (MvPolynomial ι ℚ)} {p r} (hp : p ∈ F0) (h : ∀ z ∈ Cu ι, (0 < ev z r ∧ ev z r < 1) ∧ ev z r = (ev z p + 2) ^ 2 / 2 - 3 ∧ |ev z p - 2 / 3| < 1 / 1000) : Ad F0 r := by
  rintro F hF ⟨ν, i, X, e, L, Q, P, c⟩
  obtain ⟨jp, rfl⟩ := c p (hF hp)
  refine ⟨ν ⊕ Unit, inferInstance, _, _, _, _, P.ext (fun _ => r) [] [(.inl jp, .inr ())] (by simp) (fun z hz _ => (h z hz).1) (fun z hz => by simp [Lin]) (fun z hz => ?_) (fun z hz => by simpa using (h z hz).2.2) (fun z hz x hx _ hq k => ?_), ?_⟩
  · intro s hs; rw [List.mem_singleton.1 hs]; show 2 * (ev z r + 3) = (ev z (X jp) + 2) ^ 2; rw [(h z hz).2.1]; ring
  · have := hq _ (List.mem_singleton_self _); simp only [hx] at this; rw [(h z hz).2.1]; linarith
  · rintro s (rfl | hs)
    · exact ⟨.inr (), rfl⟩
    · obtain ⟨j, hj⟩ := c s hs; exact ⟨.inl j, hj⟩

/-- division by an integer N ≥ 2: the quotient is forced by repeated addition back to its dividend -/
theorem Ad.div {F0 : Set (MvPolynomial ι ℚ)} {p r} (hp : p ∈ F0) {N : ℕ} (hN : 2 ≤ N) (h : ∀ z ∈ Cu ι, (N : ℝ) * ev z r = ev z p) : Ad F0 r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rintro F hF ⟨ν, i, X, e, L, Q, P, c⟩
  obtain ⟨jp, rfl⟩ := c p (hF hp)
  have rp : ∀ z ∈ Cu ι, 0 < ev z r := fun z hz => by
    have := (P.pos z hz jp).1; rw [← h z hz] at this; exact pos_of_mul_pos_right this (Nat.cast_nonneg _)
  have vR : ∀ z (k : Fin (n + 1)), ev z (C ((k : ℕ) + 1 : ℚ) * r) = ((k : ℕ) + 1 : ℝ) * ev z r := fun z k => by simp
  refine ⟨ν ⊕ Fin (n + 1), inferInstance, _, _, _, _, P.ext (fun k : Fin (n + 1) => C ((k : ℕ) + 1 : ℚ) * r)
    ((.inr 0, .inr (Fin.last n), .inl jp, 0) :: (List.finRange n).map fun k => (.inr 0, .inr k.castSucc, .inr k.succ, 0)) [] (fun r hr => ?_) (fun z hz k => ?_) (fun z hz s hs => ?_) (fun z hz => by simp [Sqr]) (fun z hz => by simp) (fun z hz x hx hl _ => ?_), ?_⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact .inl rfl
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr; exact .inl rfl
  · rw [vR]
    have k1 : ((k : ℕ) : ℝ) + 1 < ((2 + n : ℕ) : ℝ) := by have := k.2; exact_mod_cast (by omega : (k : ℕ) + 1 < 2 + n)
    have := mul_lt_mul_of_pos_right k1 (rp z hz)
    rw [h z hz] at this
    exact ⟨mul_pos (by positivity) (rp z hz), this.trans (P.pos z hz jp).2⟩
  · rcases List.mem_cons.1 hs with rfl | hs
    · show ev z (C _ * r) + ev z (C _ * r) = ev z (X jp) + ((0 : ℕ) : ℝ)
      rw [vR, vR, ← h z hz]; push_cast; simp; ring
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
      show ev z (C _ * r) + ev z (C _ * r) = ev z (C _ * r) + ((0 : ℕ) : ℝ)
      rw [vR, vR, vR]; push_cast; simp; ring
  · have a0 := hl _ List.mem_cons_self
    have a1 : ∀ k : Fin n, x (.inr 0) + x (.inr k.castSucc) = x (.inr k.succ) + ((0 : ℕ) : ℝ) := fun k => hl _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩))
    have a2 : ∀ k : Fin (n + 1), x (.inr k) = ((k : ℕ) + 1 : ℝ) * x (.inr 0) := fun k => by
      refine Fin.induction (motive := fun k : Fin (n + 1) => x (.inr k) = ((k : ℕ) + 1 : ℝ) * x (.inr 0)) ?_ (fun k ih => ?_) k
      · rw [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
      have := a1 k
      rw [ih] at this
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_zero, add_zero] at this ⊢
      push_cast; linarith
    have a3 : x (.inr 0) = ev z r := by
      simp only [hx, Nat.cast_zero, add_zero] at a0
      rw [a2 (Fin.last n), ← h z hz] at a0
      have np : (0 : ℝ) < ((2 + n : ℕ) : ℝ) := by positivity
      refine mul_left_cancel₀ np.ne' ?_
      rw [← a0, Fin.val_last]; push_cast; ring
    intro k; rw [vR, a2, a3]
  · rintro s (rfl | hs)
    · exact ⟨.inr 0, by simp⟩
    · obtain ⟨j, hj⟩ := c s hs; exact ⟨.inl j, hj⟩

/-- an integer multiple by repeated addition -/
theorem Ad.mul {F0 : Set (MvPolynomial ι ℚ)} {p : MvPolynomial ι ℚ} (hp : p ∈ F0) (h0 : ∀ z ∈ Cu ι, 0 < ev z p) : ∀ N : ℕ, 1 ≤ N → (∀ z ∈ Cu ι, (N : ℝ) * ev z p < 1) → Ad F0 (C (N : ℚ) * p) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro _; rw [Nat.cast_one, C_1, one_mul]; exact Ad.of_mem hp
  | succ N hN ih =>
    intro h
    have k : ∀ z ∈ Cu ι, (N : ℝ) * ev z p < 1 := fun z hz => by have := h z hz; push_cast at this; linarith [h0 z hz]
    refine (ih k).trans (Ad.add (p := C (N : ℚ) * p) (q := p) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hp) (g := 0) (.inl rfl) fun z hz => ⟨⟨?_, ?_⟩, ?_⟩)
    · simp only [ev_mul, ev_C]; have := h0 z hz; push_cast; positivity
    · have := h z hz; simpa using this
    · simp; ring

theorem evext {p q : MvPolynomial ι ℚ} (h : ∀ z : ι → ℝ, ev z p = ev z q) : p = q := by
  refine MvPolynomial.funext fun x => ?_
  have c : ∀ p : MvPolynomial ι ℚ, ev (fun i => (x i : ℝ)) p = ((eval x p : ℚ) : ℝ) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [ev_add, hp, hq, map_add]; push_cast; rfl
    | mul_X p i hp => rw [ev_mul, hp, ev_X, map_mul, eval_X]; push_cast; rfl
  have := h fun i => (x i : ℝ)
  rw [c, c] at this; exact_mod_cast this

/-- the start: the free names and a = 1/3, b = 2/3, forced by a + a = b, b + b = a + 1 -/
noncomputable def Bs (ι : Type*) : Set (MvPolynomial ι ℚ) := insert (C (1 / 3)) (insert (C (2 / 3)) (Set.range MvPolynomial.X))

theorem start [Fintype ι] : Good (Bs ι) := by
  let σ := Fintype.equivFin ι
  refine ⟨Fin (Fintype.card ι) ⊕ Bool, inferInstance, Sum.elim (fun k => MvPolynomial.X (σ.symm k)) fun b => if b then C (2 / 3) else C (1 / 3), fun i => .inl (σ i),
    [(.inr false, .inr false, .inr true, 0), (.inr true, .inr true, .inr false, 1)], [], ⟨by simp, fun z hz j => ?_, fun z hz => ?_, fun z hz => by simp [Sqr], fun z hz => by simp, fun i => by simp, fun x hx hl _ j => ?_⟩, ?_⟩
  · rcases j with j | (_ | _)
    · simpa using hz _
    · simp; norm_num
    · simp; norm_num
  · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
    · simp; norm_num
    · rw [List.mem_singleton.1 hr]; simp; norm_num
  · have a := hl _ List.mem_cons_self
    have b := hl _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    simp only [Nat.cast_zero, Nat.cast_one, add_zero] at a b
    rcases j with j | (_ | _)
    · simp
    · simp; linarith
    · simp; linarith
  · rintro p (rfl | rfl | ⟨i, rfl⟩)
    exacts [⟨.inr false, rfl⟩, ⟨.inr true, rfl⟩, ⟨.inl (σ i), by simp⟩]

/-- PRODUCTS. With Q(x) = (x + 2)^2/2 - 3, c = 2/3, h = 1/3000: w = uv iff Q(c + h(u + v)) - Q(c + hu) - Q(c + hv) + Q(c) = h^2 w -/
theorem Ad.prod {F0 : Set (MvPolynomial ι ℚ)} {p q : MvPolynomial ι ℚ} (hB : C (2 / 3) ∈ F0) (hp : p ∈ F0) (hq : q ∈ F0) (rp : ∀ z ∈ Cu ι, 0 < ev z p ∧ ev z p < 1) (rq : ∀ z ∈ Cu ι, 0 < ev z q ∧ ev z q < 1) : Ad F0 (p * q) := by
  let hu : MvPolynomial ι ℚ := C (1 / 3000) * p
  let hv : MvPolynomial ι ℚ := C (1 / 3000) * q
  let x1 : MvPolynomial ι ℚ := C (2 / 3) + hu
  let x2 : MvPolynomial ι ℚ := C (2 / 3) + hv
  let x3 : MvPolynomial ι ℚ := x1 + hv
  let sq : MvPolynomial ι ℚ → MvPolynomial ι ℚ := fun x => C (1 / 2) * (x + C 2) ^ 2 + C (-3)
  let d1 : MvPolynomial ι ℚ := sq x3 + -sq x1
  let d2 : MvPolynomial ι ℚ := sq x2 + -sq (C (2 / 3))
  let d3 : MvPolynomial ι ℚ := d1 + -d2
  let w1 : MvPolynomial ι ℚ := C ((3000 : ℕ) : ℚ) * d3
  have e : p * q = C ((3000 : ℕ) : ℚ) * w1 := evext fun z => by simp [w1, d3, d2, d1, sq, x3, x2, x1, hu, hv]; ring
  rw [e]
  have eq3 : ∀ z, ev z d3 = 1 / 9000000 * (ev z p * ev z q) := fun z => by simp [d3, d2, d1, sq, x3, x2, x1, hu, hv]; ring
  refine Ad.trans (Ad.div (r := hu) hp (N := 3000) (by norm_num) fun z _ => by simp [hu]) ?_
  refine Ad.trans (Ad.div (p := q) (r := hv) (by simp [hq]) (N := 3000) (by norm_num) fun z _ => by simp [hv]) ?_
  refine Ad.trans (Ad.add (p := C (2 / 3)) (q := hu) (r := x1) (by simp [hB]) (by simp) (g := 0) (.inl rfl) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; simp [x1, hu]; constructor <;> linarith
  refine Ad.trans (Ad.add (p := C (2 / 3)) (q := hv) (r := x2) (by simp [hB]) (by simp) (g := 0) (.inl rfl) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := rq z hz; simp [x2, hv]; constructor <;> linarith
  refine Ad.trans (Ad.add (p := x1) (q := hv) (r := x3) (by simp) (by simp) (g := 0) (.inl rfl) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; obtain ⟨a', b'⟩ := rq z hz; simp [x3, x1, hu, hv]; constructor <;> linarith
  have sr : ∀ z (x : MvPolynomial ι ℚ), 2 / 3 ≤ ev z x → ev z x < 2 / 3 + 1 / 1000 → (0 < ev z (sq x) ∧ ev z (sq x) < 1) ∧ ev z (sq x) = (ev z x + 2) ^ 2 / 2 - 3 ∧ |ev z x - 2 / 3| < 1 / 1000 := fun z x h1 h2 => by
    have e : ev z (sq x) = (ev z x + 2) ^ 2 / 2 - 3 := by simp [sq]; ring
    rw [e, abs_lt]
    exact ⟨⟨by nlinarith, by nlinarith⟩, rfl, by linarith, by linarith⟩
  refine Ad.trans (Ad.sqr (p := C (2 / 3)) (r := sq (C (2 / 3))) (by simp [hB]) fun z hz => sr z _ (by simp) (by simp)) ?_
  refine Ad.trans (Ad.sqr (p := x1) (r := sq x1) (by simp) fun z hz => sr z _ ?_ ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; simp [x1, hu]; linarith
  · obtain ⟨a, b⟩ := rp z hz; simp [x1, hu]; linarith
  refine Ad.trans (Ad.sqr (p := x2) (r := sq x2) (by simp) fun z hz => sr z _ ?_ ?_) ?_
  · obtain ⟨a, b⟩ := rq z hz; simp [x2, hv]; linarith
  · obtain ⟨a, b⟩ := rq z hz; simp [x2, hv]; linarith
  refine Ad.trans (Ad.sqr (p := x3) (r := sq x3) (by simp) fun z hz => sr z _ ?_ ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; obtain ⟨a', b'⟩ := rq z hz; simp [x3, x1, hu, hv]; linarith
  · obtain ⟨a, b⟩ := rp z hz; obtain ⟨a', b'⟩ := rq z hz; simp [x3, x1, hu, hv]; linarith
  refine Ad.trans (Ad.sub (p := sq x3) (q := sq x1) (r := d1) (by simp) (by simp) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; obtain ⟨a', b'⟩ := rq z hz
    have ab := mul_pos a a'
    have e : ev z d1 = 1 / 3000 * ev z q * (8 / 3) + 1 / 9000000 * (ev z p * ev z q) + 1 / 18000000 * ev z q ^ 2 := by simp [d1, sq, x3, x1, hu, hv]; ring
    refine ⟨⟨?_, ?_⟩, by simp [d1]⟩
    · rw [e]; positivity
    · rw [e]; nlinarith
  refine Ad.trans (Ad.sub (p := sq x2) (q := sq (C (2 / 3))) (r := d2) (by simp) (by simp) fun z hz => ?_) ?_
  · obtain ⟨a', b'⟩ := rq z hz
    have e : ev z d2 = 1 / 3000 * ev z q * (8 / 3) + 1 / 18000000 * ev z q ^ 2 := by simp [d2, sq, x2, hv]; ring
    refine ⟨⟨?_, ?_⟩, by simp [d2]⟩
    · rw [e]; positivity
    · rw [e]; nlinarith
  have r3 : ∀ z ∈ Cu ι, 0 < ev z p * ev z q ∧ ev z p * ev z q < 1 := fun z hz => ⟨mul_pos (rp z hz).1 (rq z hz).1, (mul_lt_of_lt_one_left (rq z hz).1 (rp z hz).2).trans (rq z hz).2⟩
  refine Ad.trans (Ad.sub (p := d1) (q := d2) (r := d3) (by simp) (by simp) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := r3 z hz
    refine ⟨by rw [eq3]; constructor <;> linarith, by simp [d3]⟩
  refine Ad.trans (Ad.mul (p := d3) (by simp) (fun z hz => by rw [eq3]; linarith [(r3 z hz).1]) 3000 (by norm_num) fun z hz => by rw [eq3]; push_cast; linarith [(r3 z hz).2]) ?_
  exact Ad.mul (p := w1) (by simp [w1]) (fun z hz => by simp only [w1, ev_mul, ev_C, eq3]; push_cast; linarith [(r3 z hz).1]) 3000 (by norm_num) fun z hz => by simp only [w1, ev_mul, ev_C, eq3]; push_cast; linarith [(r3 z hz).2]

/-- the constant a/(3K) -/
theorem Ad.const {F0 : Set (MvPolynomial ι ℚ)} (hA : C (1 / 3) ∈ F0) {a K : ℕ} (h1 : 1 ≤ a) (h2 : a < K) (hK : 2 ≤ K) : Ad F0 (C ((a : ℚ) / (3 * K))) := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have e : (C ((a : ℚ) / (3 * K)) : MvPolynomial ι ℚ) = C (a : ℚ) * C (1 / (3 * (K : ℚ))) := by rw [← C_mul]; congr 1; ring
  rw [e]
  refine Ad.trans (Ad.div (p := C (1 / 3)) (r := C (1 / (3 * (K : ℚ)))) hA hK fun z _ => by simp; field_simp) (Ad.mul (Set.mem_insert _ _) (fun z _ => by simp; positivity) a h1 fun z _ => ?_)
  have : (a : ℝ) < K := by exact_mod_cast h2
  rw [ev_C]; push_cast
  rw [mul_one_div, div_lt_one (by positivity)]; linarith

/-- EVERY POLYNOMIAL, up to one positive rational factor, is a difference of two names: monomials by successive products, denominators cleared, all summands divided by an integer that exceeds the counts -/
theorem names (P : MvPolynomial ι ℚ) : ∃ lam : ℚ, 0 < lam ∧ ∃ p q : MvPolynomial ι ℚ, (∀ z ∈ Cu ι, (0 < ev z p ∧ ev z p < 1 / 2) ∧ (0 < ev z q ∧ ev z q < 1 / 2) ∧ ev z p - ev z q = lam * ev z P) ∧ Ad (Bs ι) p ∧ Ad (Bs ι) q := by
  have hA : (C (1 / 3) : MvPolynomial ι ℚ) ∈ Bs ι := Set.mem_insert _ _
  have hB : (C (2 / 3) : MvPolynomial ι ℚ) ∈ Bs ι := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    let K := c.num.natAbs + 2
    let a := c.num.toNat + 1
    let b := (-c.num).toNat + 1
    have aK : a < K := by omega
    have bK : b < K := by omega
    have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have rg : ∀ (a : ℕ) (z : ι → ℝ), 1 ≤ a → a < K → 0 < ev z (C ((a : ℚ) / (3 * K))) ∧ ev z (C ((a : ℚ) / (3 * K))) < 1 / 2 := fun a z h1 h2 => by
      have a0 : (0 : ℝ) < a := by exact_mod_cast h1
      have a1 : (a : ℝ) < K := by exact_mod_cast h2
      rw [ev_C]; push_cast
      exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
    have lp : (0 : ℚ) < (c.den : ℚ) / (3 * K) := by
      have h1 : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
      have h2 : (0 : ℚ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    refine ⟨(c.den : ℚ) / (3 * K), lp, C ((a : ℚ) / (3 * K)), C ((b : ℚ) / (3 * K)), fun z _ => ⟨rg a z (by omega) aK, rg b z (by omega) bK, ?_⟩, Ad.const hA (by omega) aK (by omega), Ad.const hA (by omega) bK (by omega)⟩
    have e : ((a : ℤ) - b : ℤ) = c.num := by omega
    have e' : (a : ℝ) - b = c.num := by exact_mod_cast e
    have d0 : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
    have c' : (c : ℝ) = c.num / c.den := Rat.cast_def c
    simp only [ev_C]; push_cast
    rw [c', ← e']; field_simp
  | add P1 P2 h1 h2 =>
    obtain ⟨l1, l1p, p1, q1, r1, a1, b1⟩ := h1
    obtain ⟨l2, l2p, p2, q2, r2, a2, b2⟩ := h2
    let n1 := l1.num.toNat
    let n2 := l2.num.toNat
    have n1p : 1 ≤ n1 := by have := Rat.num_pos.2 l1p; omega
    have n2p : 1 ≤ n2 := by have := Rat.num_pos.2 l2p; omega
    have e1 : (l1 : ℝ) = n1 / l1.den := by
      have h : ((n1 : ℤ)) = l1.num := by have := Rat.num_pos.2 l1p; omega
      have h' : (n1 : ℝ) = l1.num := by exact_mod_cast h
      rw [h']; exact Rat.cast_def l1
    have e2 : (l2 : ℝ) = n2 / l2.den := by
      have h : ((n2 : ℤ)) = l2.num := by have := Rat.num_pos.2 l2p; omega
      have h' : (n2 : ℝ) = l2.num := by exact_mod_cast h
      rw [h']; exact Rat.cast_def l2
    let α := n2 * l1.den
    let β := n1 * l2.den
    have α1 : 1 ≤ α := Nat.mul_pos n2p l1.den_pos
    have β1 : 1 ≤ β := Nat.mul_pos n1p l2.den_pos
    let K := α + β + 1
    have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have Ke : (K : ℝ) = α + β + 1 := by simp only [K]; push_cast; ring
    have α0 : (0 : ℝ) < α := by exact_mod_cast α1
    have β0 : (0 : ℝ) < β := by exact_mod_cast β1
    let cb : MvPolynomial ι ℚ → MvPolynomial ι ℚ → MvPolynomial ι ℚ := fun p q => C (α : ℚ) * (C (1 / (K : ℚ)) * p) + C (β : ℚ) * (C (1 / (K : ℚ)) * q)
    have ce : ∀ p q z, ev z (cb p q) = (α * ev z p + β * ev z q) / K := fun p q z => by simp [cb]; field_simp
    have cr : ∀ p q z, 0 < ev z p ∧ ev z p < 1 / 2 → 0 < ev z q ∧ ev z q < 1 / 2 → 0 < ev z (cb p q) ∧ ev z (cb p q) < 1 / 2 := fun p q z hp hq => by
      rw [ce]
      refine ⟨div_pos (add_pos (mul_pos α0 hp.1) (mul_pos β0 hq.1)) K0, ?_⟩
      rw [div_lt_iff₀ K0, Ke]; nlinarith [mul_lt_mul_of_pos_left hp.2 α0, mul_lt_mul_of_pos_left hq.2 β0]
    have ca : ∀ p q, (∀ z ∈ Cu ι, 0 < ev z p ∧ ev z p < 1 / 2) → (∀ z ∈ Cu ι, 0 < ev z q ∧ ev z q < 1 / 2) → Ad (Bs ι) p → Ad (Bs ι) q → Ad (Bs ι) (cb p q) := fun p q hp hq ap aq => by
      have K2 : 2 ≤ K := by omega
      have bd : ∀ (γ : ℕ) (p : MvPolynomial ι ℚ) (z), (γ : ℝ) ≤ K → 0 < ev z p ∧ ev z p < 1 / 2 → (γ : ℝ) * ev z (C (1 / (K : ℚ)) * p) < 1 / 2 := fun γ p z hγ h => by
        have : (γ : ℝ) * ev z (C (1 / (K : ℚ)) * p) = γ * ev z p / K := by simp; field_simp
        rw [this, div_lt_iff₀ K0]; nlinarith [mul_le_mul_of_nonneg_right hγ h.1.le]
      have ps : ∀ (p : MvPolynomial ι ℚ) z, 0 < ev z p → 0 < ev z (C (1 / (K : ℚ)) * p) := fun p z h => by simp; positivity
      refine ap.trans (Ad.trans (aq.up (Set.subset_insert _ _)) ?_)
      refine Ad.trans (Ad.div (p := p) (r := C (1 / (K : ℚ)) * p) (by simp) K2 fun z _ => by rw [ev_mul, ev_C]; push_cast; field_simp) ?_
      refine Ad.trans (Ad.div (p := q) (r := C (1 / (K : ℚ)) * q) (by simp) K2 fun z _ => by rw [ev_mul, ev_C]; push_cast; field_simp) ?_
      refine Ad.trans (Ad.mul (p := C (1 / (K : ℚ)) * p) (by simp) (fun z hz => ps _ _ (hp z hz).1) α α1 fun z hz => by linarith [bd α p z (by rw [Ke]; linarith) (hp z hz)]) ?_
      refine Ad.trans (Ad.mul (p := C (1 / (K : ℚ)) * q) (by simp) (fun z hz => ps _ _ (hq z hz).1) β β1 fun z hz => by linarith [bd β q z (by rw [Ke]; linarith) (hq z hz)]) ?_
      refine Ad.add (p := C (α : ℚ) * (C (1 / (K : ℚ)) * p)) (q := C (β : ℚ) * (C (1 / (K : ℚ)) * q)) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _) (g := 0) (.inl rfl) fun z hz => ?_
      obtain ⟨u, w⟩ := cr p q z (hp z hz) (hq z hz)
      exact ⟨⟨u, by linarith⟩, by simp [cb]⟩
    refine ⟨n1 * n2 / K, ?_, cb p1 p2, cb q1 q2, fun z hz => ⟨cr _ _ z (r1 z hz).1 (r2 z hz).1, cr _ _ z (r1 z hz).2.1 (r2 z hz).2.1, ?_⟩, ca _ _ (fun z hz => (r1 z hz).1) (fun z hz => (r2 z hz).1) a1 a2, ca _ _ (fun z hz => (r1 z hz).2.1) (fun z hz => (r2 z hz).2.1) b1 b2⟩
    · have x1 : (0 : ℚ) < n1 := by exact_mod_cast n1p
      have x2 : (0 : ℚ) < n2 := by exact_mod_cast n2p
      have x3 : (0 : ℚ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    · have u1 := (r1 z hz).2.2
      have u2 := (r2 z hz).2.2
      have d1 : (l1.den : ℝ) ≠ 0 := by exact_mod_cast l1.den_pos.ne'
      have d2 : (l2.den : ℝ) ≠ 0 := by exact_mod_cast l2.den_pos.ne'
      rw [e1, div_mul_eq_mul_div, eq_div_iff d1] at u1
      rw [e2, div_mul_eq_mul_div, eq_div_iff d2] at u2
      rw [ce, ce, ← sub_div, ev_add]; push_cast
      rw [div_mul_eq_mul_div]; congr 1
      simp only [α, β]; push_cast
      linear_combination (n2 : ℝ) * u1 + (n1 : ℝ) * u2
  | mul_X P i h =>
    obtain ⟨l, lp, p, q, r, a, b⟩ := h
    have hX : (MvPolynomial.X i : MvPolynomial ι ℚ) ∈ Bs ι := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have rX : ∀ z ∈ Cu ι, 0 < ev z (MvPolynomial.X i) ∧ ev z (MvPolynomial.X i) < 1 := fun z hz => by rw [ev_X]; exact hz i
    have pr : ∀ p, (∀ z ∈ Cu ι, 0 < ev z p ∧ ev z p < 1 / 2) → Ad (Bs ι) p → Ad (Bs ι) (p * MvPolynomial.X i) := fun p hp ap =>
      ap.trans (Ad.prod (Set.mem_insert_of_mem _ hB) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hX) (fun z hz => ⟨(hp z hz).1, by linarith [(hp z hz).2]⟩) rX)
    have bd : ∀ p z, z ∈ Cu ι → 0 < ev z p ∧ ev z p < 1 / 2 → 0 < ev z (p * MvPolynomial.X i) ∧ ev z (p * MvPolynomial.X i) < 1 / 2 := fun p z hz h => by
      rw [ev_mul]; exact ⟨mul_pos h.1 (rX z hz).1, by nlinarith [(rX z hz).1, (rX z hz).2, h.1, h.2]⟩
    refine ⟨l, lp, p * MvPolynomial.X i, q * MvPolynomial.X i, fun z hz => ⟨bd p z hz (r z hz).1, bd q z hz (r z hz).2.1, ?_⟩, pr p (fun z hz => (r z hz).1) a, pr q (fun z hz => (r z hz).2.1) b⟩
    rw [ev_mul, ev_mul, ev_mul, ← sub_mul, (r z hz).2.2]; ring

/-- the names for a list of equations c = 0: c = 0 iff p = q iff q + a = r, with the common output r = p + a -/
theorem outputs [Fintype ι] (Cs : List (MvPolynomial ι ℚ)) : ∃ F : Set (MvPolynomial ι ℚ), Bs ι ⊆ F ∧ Good F ∧ ∀ c ∈ Cs, ∃ q ∈ F, ∃ r ∈ F, ∀ z ∈ Cu ι, (ev z q + 1 / 3 = ev z r ↔ ev z c = 0) := by
  induction Cs with
  | nil => exact ⟨Bs ι, le_rfl, start, by simp⟩
  | cons c Cs ih =>
    obtain ⟨F, h1, h2, h3⟩ := ih
    obtain ⟨l, l0, p, q, hr, ap, aq⟩ := names c
    have ar : Ad (insert p (Bs ι)) (p + C (1 / 3)) := Ad.add (p := p) (q := C (1 / 3)) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (g := 0) (.inl rfl) fun z hz => by
      have := (hr z hz).1
      simp; constructor <;> linarith
    have s1 : F ⊆ insert (p + C (1 / 3)) (insert p (insert q F)) := fun x hx => by simp [hx]
    refine ⟨_, h1.trans s1, ar _ (Set.insert_subset_insert (h1.trans (Set.subset_insert _ _))) (ap _ (h1.trans (Set.subset_insert _ _)) (aq F h1 h2)), fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · refine ⟨q, by simp, _, Set.mem_insert _ _, fun z hz => ?_⟩
      have := (hr z hz).2.2
      have l0' : (l : ℝ) ≠ 0 := by exact_mod_cast l0.ne'
      rw [ev_add, ev_C]; push_cast
      constructor
      · intro h; exact (mul_eq_zero.1 (this.symm.trans (by linarith))).resolve_left l0'
      · intro h; rw [h, mul_zero] at this; linarith
    · obtain ⟨q, hq, r, hr, h⟩ := h3 d hd
      exact ⟨q, s1 hq, r, s1 hr, h⟩

/-- THE EQUATIONS c = 0 IN THE CUBE as a system of the two kinds -/
theorem system [Fintype ι] (Cs : List (MvPolynomial ι ℚ)) :
    ∃ (n : ℕ) (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) (X : Fin n → MvPolynomial ι ℚ) (e : ι → Fin n),
      (∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1) ∧ (∀ i, X (e i) = MvPolynomial.X i) ∧
      (∀ z ∈ Cu ι, (∀ c ∈ Cs, ev z c = 0) → (fun j => ev z (X j)) ∈ Solutions L Q) ∧
      ∀ x ∈ Solutions L Q, (fun i => x (e i)) ∈ Cu ι ∧ (∀ c ∈ Cs, ev (fun i => x (e i)) c = 0) ∧ (∀ j, x j = ev (fun i => x (e i)) (X j)) ∧ ∀ r ∈ Q, |x r.1 - 2 / 3| < 1 / 1000 := by
  classical
  obtain ⟨F, h1, ⟨ν, _, X, e, L, Q, P, c⟩, h3⟩ := outputs Cs
  obtain ⟨ja, ha⟩ := c _ (h1 (Set.mem_insert _ _))
  choose! q hq r hr hc using h3
  have : Nonempty ν := ⟨ja⟩
  choose! ix hix using c
  let σ := Fintype.equivFin ν
  let L3 : List (ν × ν × ν × ℕ) := Cs.map fun d => (ix (q d), ja, ix (r d), 0)
  have l3 : ∀ z ∈ Cu ι, Lin (fun j => ev z (X j)) L3 ↔ ∀ d ∈ Cs, ev z d = 0 := fun z hz => by
    have k : ∀ d ∈ Cs, (ev z (X (ix (q d))) + ev z (X ja) = ev z (X (ix (r d))) + ((0 : ℕ) : ℝ) ↔ ev z d = 0) := fun d hd => by
      rw [← hc d hd z hz, hix _ (hq d hd), hix _ (hr d hd), ha]; simp
    refine ⟨fun h d hd => (k d hd).1 (h _ (List.mem_map.2 ⟨d, hd, rfl⟩)), fun h s hs => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hs
    exact (k d hd).2 (h d hd)
  have so : ∀ x : Fin (Fintype.card ν) → ℝ, x ∈ Solutions ((L ++ L3).map fun r => (σ r.1, σ r.2.1, σ r.2.2.1, r.2.2.2)) (Q.map fun r => (σ r.1, σ r.2)) ↔
      (∀ j, 0 < x (σ j) ∧ x (σ j) < 1) ∧ (Lin (fun j => x (σ j)) L ∧ Lin (fun j => x (σ j)) L3) ∧ Sqr (fun j => x (σ j)) Q := fun x => by
    refine and_congr ⟨fun h j => h _, fun h j => by have := h (σ.symm j); rwa [σ.apply_symm_apply] at this⟩ (and_congr ?_ ?_)
    · constructor
      · intro h
        exact ⟨fun r hr => h _ (List.mem_map.2 ⟨r, List.mem_append_left _ hr, rfl⟩), fun r hr => h _ (List.mem_map.2 ⟨r, List.mem_append_right _ hr, rfl⟩)⟩
      · rintro ⟨h, h'⟩ s hs
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
        rcases List.mem_append.1 hr with hr | hr; exacts [h r hr, h' r hr]
    · constructor
      · intro h r hr; exact h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
      · rintro h s hs
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
        exact h r hr
  refine ⟨Fintype.card ν, _, _, fun j => X (σ.symm j), fun i => σ (e i), fun s hs => ?_, fun i => by simp [P.coord], fun z hz h => (so _).2 ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    rcases List.mem_append.1 hr with hr | hr
    · exact P.g01 r hr
    · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hr; exact .inl rfl
  · simp only [σ.symm_apply_apply]
    exact ⟨P.pos z hz, ⟨P.lin z hz, (l3 z hz).2 h⟩, P.sq z hz⟩
  · obtain ⟨a, ⟨b, b'⟩, d⟩ := (so x).1 hx
    have cu : (fun i => x (σ (e i))) ∈ Cu ι := fun i => a _
    have u := P.uniq (fun j => x (σ j)) cu b d
    refine ⟨cu, (l3 _ cu).1 ?_, fun j => by have := u (σ.symm j); rwa [σ.apply_symm_apply] at this, fun s hs => ?_⟩
    · have : (fun j => ev (fun i => x (σ (e i))) (X j)) = fun j => x (σ j) := funext fun j => (u j).symm
      rw [this]; exact b'
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
      show |x (σ r.1) - _| < _
      rw [u r.1]; exact P.near _ cu r hr

end programs

section normal

variable {s : Type*}

/-- the point (t, 1/2 + t y) -/
noncomputable def tu (t : ℝ) (y : s → ℝ) : Option s → ℝ := fun o => o.elim t fun i => 1 / 2 + t * y i

/-- substitute y_i = (u_i - 1/2)/t and clear the powers of t -/
theorem hom (P : MvPolynomial s ℚ) : ∃ (d : ℕ) (P' : MvPolynomial (Option s) ℚ), ∀ (t : ℝ) (y : s → ℝ), ev (tu t y) P' = t ^ d * ev y P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun t y => by simp⟩
  | add P1 P2 h1 h2 =>
    obtain ⟨d1, P1', h1⟩ := h1; obtain ⟨d2, P2', h2⟩ := h2
    refine ⟨d1 + d2, MvPolynomial.X none ^ d2 * P1' + MvPolynomial.X none ^ d1 * P2', fun t y => ?_⟩
    simp only [ev_add, ev_mul, ev_pow, ev_X, h1, h2, show tu t y none = t from rfl]; ring
  | mul_X P i h =>
    obtain ⟨d, P', h⟩ := h
    refine ⟨d + 1, P' * (MvPolynomial.X (some i) + C (-1 / 2)), fun t y => ?_⟩
    simp only [ev_add, ev_mul, ev_X, ev_C, h, show tu t y (some i) = 1 / 2 + t * y i from rfl]; push_cast; ring

theorem bounded {σ : Type*} (P : MvPolynomial σ ℚ) : ∃ M : ℕ, 0 < M ∧ ∀ z ∈ Cu σ, |ev z P| < M := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨M, hM⟩ := exists_nat_gt |(a : ℝ)|
    exact ⟨M, by exact_mod_cast (abs_nonneg _).trans_lt hM, fun z _ => by rwa [ev_C]⟩
  | add P1 P2 h1 h2 =>
    obtain ⟨M1, m1, h1⟩ := h1; obtain ⟨M2, m2, h2⟩ := h2
    refine ⟨M1 + M2, by omega, fun z hz => ?_⟩
    rw [ev_add]; push_cast; exact (abs_add_le _ _).trans_lt (add_lt_add (h1 z hz) (h2 z hz))
  | mul_X P i h =>
    obtain ⟨M, m, h⟩ := h
    refine ⟨M, m, fun z hz => ?_⟩
    rw [ev_mul, ev_X, abs_mul, abs_of_pos (hz i).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hz i).2.le).trans_lt (h z hz)

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem st_basic {s k : Type*} [Fintype s] [Fintype k] (E H : Finset (MvPolynomial s ℚ)) (f : k → (s → ℝ) → ℝ)
    (hf : ∀ l, IsReg (Basic E H) (f l)) (h01 : ∀ l, ∀ y ∈ Basic E H, 0 < f l y ∧ f l y < 1) :
    ∃ (n : ℕ) (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) (X : (s → ℝ) → Fin n → ℝ) (Y : (Fin n → ℝ) → s → ℝ),
      (∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1) ∧
      Set.BijOn X (Basic E H) (Solutions L Q) ∧ Set.InvOn Y X (Basic E H) (Solutions L Q) ∧
      (∀ i, IsReg (Basic E H) fun y => X y i) ∧ (∀ j, IsReg (Solutions L Q) fun x => Y x j) ∧
      (∀ l, ∃ i, ∀ y ∈ Basic E H, f l y = X y i) ∧
      ∀ x ∈ Solutions L Q, ∀ r ∈ Q, |x r.1 - 2 / 3| < 1 / 1000 := by
  classical
  choose p q hpq using hf
  choose dg hm hhm using hom (s := s)
  choose M M0 hM using fun g : H => bounded (hm g.1)
  let J := Option s ⊕ (k ⊕ H)
  let T : (s → ℝ) → ℝ := fun y => (2 + ∑ i, y i ^ 2)⁻¹
  have sn : ∀ y : s → ℝ, 0 ≤ ∑ i, y i ^ 2 := fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have Tp : ∀ y, 0 < T y := fun y => inv_pos.2 (by linarith [sn y])
  have T1 : ∀ y, T y * (2 + ∑ i, y i ^ 2) = 1 := fun y => inv_mul_cancel₀ (by linarith [sn y])
  let zz : (s → ℝ) → J → ℝ := fun y => Sum.elim (tu (T y) y) (Sum.elim (fun l => f l y) fun g => ev (tu (T y) y) (hm g.1) / M g)
  let c0 : MvPolynomial J ℚ := C 2 * X (.inl none) ^ 2 + ∑ i, (X (.inl (some i)) + C (-1 / 2)) ^ 2 + -X (.inl none)
  let cE : MvPolynomial s ℚ → MvPolynomial J ℚ := fun g => rename Sum.inl (hm g)
  let ck : k → MvPolynomial J ℚ := fun l => X (.inr (.inl l)) * rename Sum.inl (hm (q l)) * X (.inl none) ^ dg (p l) + -(rename Sum.inl (hm (p l)) * X (.inl none) ^ dg (q l))
  let cH : H → MvPolynomial J ℚ := fun g => rename Sum.inl (hm g.1) + -(C (M g : ℚ) * X (.inr (.inr g)))
  let Cs : List (MvPolynomial J ℚ) := c0 :: (E.toList.map cE ++ (Finset.univ.toList.map ck ++ Finset.univ.toList.map cH))
  have csum : ∀ z : J → ℝ, ev z c0 = 2 * z (.inl none) ^ 2 + ∑ i, (z (.inl (some i)) - 1 / 2) ^ 2 - z (.inl none) := fun z => by
    have : ∀ F : Finset s, ev z (∑ i ∈ F, (X (.inl (some i)) + C (-1 / 2)) ^ 2) = ∑ i ∈ F, (z (.inl (some i)) - 1 / 2) ^ 2 := fun F => by
      induction F using Finset.induction_on with
      | empty => simp
      | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ev_add, ih]; simp; ring
    simp only [c0, ev_add, this, ev_neg, ev_mul, ev_C, ev_pow, ev_X]; push_cast; ring
  -- a point of the cube that satisfies the equations comes from a point of S
  have key : ∀ z ∈ Cu J, (∀ c ∈ Cs, ev z c = 0) ↔ (fun i => (z (.inl (some i)) - 1 / 2) / z (.inl none)) ∈ Basic E H ∧ z = zz fun i => (z (.inl (some i)) - 1 / 2) / z (.inl none) := by
    intro z hz
    set t := z (.inl none) with ht
    have tp : 0 < t := (hz _).1
    set y : s → ℝ := fun i => (z (.inl (some i)) - 1 / 2) / t with hy
    have zi : (fun o => z (.inl o)) = tu t y := by
      funext o; rcases o with _ | i
      · rfl
      · show z _ = 1 / 2 + t * ((z _ - 1 / 2) / t); rw [mul_div_cancel₀ _ tp.ne']; ring
    have rn : ∀ P : MvPolynomial s ℚ, ev z (rename Sum.inl (hm P)) = t ^ dg P * ev y P := fun P => by rw [ev_rename', zi, hhm]
    have a0 : ev z c0 = 0 ↔ t = T y := by
      rw [csum]
      have : ∑ i, (z (.inl (some i)) - 1 / 2) ^ 2 = t ^ 2 * ∑ i, y i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hy]; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 tp.ne')]
      rw [this, show 2 * t ^ 2 + t ^ 2 * ∑ i, y i ^ 2 - t = t * (t * (2 + ∑ i, y i ^ 2) - 1) by ring, mul_eq_zero, or_iff_right tp.ne', sub_eq_zero]
      exact ⟨fun h => eq_inv_of_mul_eq_one_left h, fun h => by rw [h]; exact T1 y⟩
    have aE : ∀ g, ev z (cE g) = 0 ↔ ev y g = 0 := fun g => by rw [show ev z (cE g) = _ from rn g, mul_eq_zero, or_iff_right (pow_ne_zero _ tp.ne')]
    have ak : ∀ l, ev z (ck l) = 0 ↔ z (.inr (.inl l)) * ev y (q l) = ev y (p l) := fun l => by
      simp only [ck, ev_add, ev_neg, ev_mul, ev_X, ev_pow, rn, ← ht]
      rw [show z (.inr (.inl l)) * (t ^ dg (q l) * ev y (q l)) * t ^ dg (p l) + -(t ^ dg (p l) * ev y (p l) * t ^ dg (q l)) = t ^ dg (q l) * t ^ dg (p l) * (z (.inr (.inl l)) * ev y (q l) - ev y (p l)) by ring,
        mul_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ tp.ne') (pow_ne_zero _ tp.ne')), sub_eq_zero]
    have aH : ∀ g : H, ev z (cH g) = 0 ↔ z (.inr (.inr g)) = ev (tu t y) (hm g.1) / M g := fun g => by
      have m0 : (M g : ℝ) ≠ 0 := by exact_mod_cast (M0 g).ne'
      simp only [cH, ev_add, ev_neg, ev_mul, ev_X, ev_C, ev_rename', zi]; push_cast
      rw [eq_div_iff m0]; constructor <;> intro h <;> linarith
    have all : (∀ c ∈ Cs, ev z c = 0) ↔ ev z c0 = 0 ∧ (∀ g ∈ E, ev z (cE g) = 0) ∧ (∀ l, ev z (ck l) = 0) ∧ ∀ g, ev z (cH g) = 0 := by
      simp only [Cs, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨h _ (.inl rfl), fun g hg => h _ (.inr (.inl ⟨g, hg, rfl⟩)), fun l => h _ (.inr (.inr (.inl ⟨l, rfl⟩))), fun g => h _ (.inr (.inr (.inr ⟨g, rfl⟩)))⟩
      · rintro ⟨h1, h2, h3, h4⟩ c (rfl | ⟨g, hg, rfl⟩ | ⟨l, rfl⟩ | ⟨g, rfl⟩)
        exacts [h1, h2 g hg, h3 l, h4 g]
    rw [all, a0]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have yS : y ∈ Basic E H := ⟨fun g hg => (aE g).1 (h2 g hg), fun g hg => by
        have h := (aH ⟨g, hg⟩).1 (h4 ⟨g, hg⟩)
        have w0 := (hz (.inr (.inr ⟨g, hg⟩))).1
        have m0 : (0 : ℝ) < M ⟨g, hg⟩ := by exact_mod_cast M0 _
        rw [h, hhm, div_pos_iff_of_pos_right m0] at w0
        exact pos_of_mul_pos_right w0 (pow_pos tp _).le⟩
      refine ⟨yS, funext ?_⟩
      rintro (o | l | g)
      · show z (.inl o) = tu (T y) y o; rw [← h1, ← zi]
      · obtain ⟨u, w⟩ := hpq l y yS
        show _ = f l y; rw [w, eq_div_iff u]; exact (ak l).1 (h3 l)
      · show _ = ev (tu (T y) y) _ / _; rw [← h1]; exact (aH g).1 (h4 g)
    · rintro ⟨yS, h⟩
      have h1 : t = T y := congrFun h (.inl none)
      refine ⟨h1, fun g hg => (aE g).2 (yS.1 g hg), fun l => (ak l).2 ?_, fun g => (aH g).2 ?_⟩
      · obtain ⟨u, w⟩ := hpq l y yS
        rw [show z (.inr (.inl l)) = f l y from congrFun h (.inr (.inl l)), w, div_mul_cancel₀ _ u]
      · rw [h1]; exact congrFun h (.inr (.inr g))
  have zy : ∀ y : s → ℝ, (fun i => (zz y (.inl (some i)) - 1 / 2) / zz y (.inl none)) = y := fun y => funext fun i => by
    show (1 / 2 + T y * y i - 1 / 2) / T y = y i
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Tp y).ne']
  have tcu : ∀ y, tu (T y) y ∈ Cu (Option s) := fun y o => by
    have := Tp y; have h1 := T1 y; have h0 := sn y
    rcases o with _ | i
    · refine ⟨this, ?_⟩
      show T y < 1
      nlinarith
    · have hi : y i ^ 2 ≤ ∑ i, y i ^ 2 := Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      have a1 : -(2 + ∑ i, y i ^ 2) < 2 * y i := by nlinarith [sq_nonneg (y i + 1)]
      have a2 : 2 * y i < 2 + ∑ i, y i ^ 2 := by nlinarith [sq_nonneg (y i - 1)]
      have b1 := mul_lt_mul_of_pos_left a1 this
      have b2 := mul_lt_mul_of_pos_left a2 this
      show 0 < 1 / 2 + T y * y i ∧ 1 / 2 + T y * y i < 1
      constructor <;> nlinarith
  have zcu : ∀ y ∈ Basic E H, zz y ∈ Cu J := by
    rintro y hy (o | l | g)
    · exact tcu y o
    · exact h01 l y hy
    · have m0 : (0 : ℝ) < M g := by exact_mod_cast M0 g
      have e := hhm g.1 (T y) y
      refine ⟨div_pos (by rw [e]; exact mul_pos (pow_pos (Tp y) _) (hy.2 _ g.2)) m0, (div_lt_one m0).2 ((le_abs_self _).trans_lt (hM g _ (tcu y)))⟩
  obtain ⟨n, L, Q, X, e, g01, co, h1, h2⟩ := system Cs
  let XX : (s → ℝ) → Fin n → ℝ := fun y j => ev (zz y) (X j)
  let YY : (Fin n → ℝ) → s → ℝ := fun x i => (x (e (.inl (some i))) - 1 / 2) / x (e (.inl none))
  have mX : Set.MapsTo XX (Basic E H) (Solutions L Q) := fun y hy => h1 _ (zcu y hy) ((key _ (zcu y hy)).2 (by rw [zy]; exact ⟨hy, rfl⟩))
  have mY : Set.MapsTo YY (Solutions L Q) (Basic E H) := fun x hx => ((key _ (h2 x hx).1).1 (h2 x hx).2.1).1
  have YX : Set.LeftInvOn YY XX (Basic E H) := fun y _ => by
    have : ∀ i, XX y (e i) = zz y i := fun i => by show ev (zz y) (X (e i)) = _; rw [co, ev_X]
    show (fun i => (XX y (e _) - 1 / 2) / XX y (e _)) = y
    simp only [this]; exact zy y
  have XY : Set.RightInvOn YY XX (Solutions L Q) := fun x hx => by
    obtain ⟨a, b, c, -⟩ := h2 x hx
    have : (fun i => x (e i)) = zz (YY x) := ((key _ a).1 b).2
    funext j
    show ev (zz (YY x)) (X j) = x j
    rw [← this]; exact (c j).symm
  have Tr : IsReg (Basic E H) T := (((isReg_const 2).add (IsReg.sum Finset.univ fun i _ => (isReg_coord i).pow 2)).inv fun y _ => by push_cast; linarith [sn y]).congr fun y _ => by push_cast; rfl
  have tr : ∀ o, IsReg (Basic E H) fun y => tu (T y) y o := by
    rintro (_ | i)
    · exact Tr
    · exact ((isReg_const (1 / 2)).add (Tr.mul (isReg_coord i))).congr fun y _ => by push_cast; rfl
  have zr : ∀ i, IsReg (Basic E H) fun y => zz y i := by
    rintro (o | l | g)
    · exact tr o
    · exact ⟨p l, q l, hpq l⟩
    · exact ((isReg_comp (hm g.1) tr).div (isReg_const (M g)) fun y _ => by push_cast; exact_mod_cast (M0 g).ne').congr fun y _ => by push_cast; rfl
  refine ⟨n, L, Q, XX, YY, g01, Set.InvOn.bijOn ⟨YX, XY⟩ mX mY, ⟨YX, XY⟩, fun j => isReg_comp (X j) zr, fun i => ?_, fun l => ⟨e (.inr (.inl l)), fun y _ => ?_⟩, fun x hx => (h2 x hx).2.2.2⟩
  · exact (((isReg_coord _).sub (isReg_const (1 / 2))).div (isReg_coord _) fun x hx => (hx.1 _).1.ne').congr fun x _ => by push_cast; rfl
  · show _ = ev (zz y) (X (e _)); rw [co, ev_X]; rfl

end normal

end MarkedFacetsShort.BasicNormalForm
