/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Any

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_basic. Let f_l = p_l/q_l with q_l without a zero on S. The graph Gamma = {(y,t) : y in S, q_l(y) t_l = p_l(y)} is a basic set, and on it the coordinates t_l are in (0,1). By the theorem `basic_sys` (scale all quantities by t = 1/(1+sum y_i^2), write sums with constants, write a product by squares, write a square by the one rule 2(x'+3) = (x+2)^2 at x = 2/3 + a) Gamma is the set of all solutions of a system of the two kinds, every t_l is a coordinate, every name is P(y,t)/(1+sum y_i^2)^e, and y_i = (v_a - v_o)/(v_b - v_o) with v_b > v_o at each solution. The projection of Gamma to S is a bijection with the inverse y -> (y, f(y)). So the names are polynomials in regular functions divided by a regular function without a zero, that is, regular on S, and the inverse is regular on the set of solutions.

Definitions. `IsReg`: f is REGULAR on the set S: one quotient of two polynomials with rational coefficients whose denominator has no zero on S. `Solutions`: The set of ALL solutions x in (0,1)^n of the equations x_i + x_j = x_l + g, (i,j,l,g) in L, and 2 (x_j + 3) = (x_i + 2)^2, (i,j) in Q.

=== STATEMENTS
* isReg_comp : a polynomial in regular functions is regular
-/

/-! # Marked facet steps: basic square

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open MvPolynomial PT4.Ari

namespace PL.M1

open scoped Classical

/-- f is REGULAR on the set S: one quotient of two polynomials with rational coefficients whose denominator has no zero on S -/
def IsReg {s : Type*} (S : Set (s → ℝ)) (f : (s → ℝ) → ℝ) : Prop :=
  ∃ p q : MvPolynomial s ℚ, ∀ y ∈ S, ev y q ≠ 0 ∧ f y = ev y p / ev y q

/-- the set of ALL solutions x in (0,1)^n of the equations x_i + x_j = x_l + g, (i,j,l,g) in L, and 2 (x_j + 3) = (x_i + 2)^2, (i,j) in Q -/
def Solutions {n : ℕ} (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i ∧ x i < 1) ∧ (∀ r ∈ L, x r.1 + x r.2.1 = x r.2.2.1 + (r.2.2.2 : ℝ)) ∧ ∀ r ∈ Q, 2 * (x r.2 + 3) = (x r.1 + 2) ^ 2}

section

variable {s : Type*} {S : Set (s → ℝ)}

theorem IsReg.congr {f g : (s → ℝ) → ℝ} (h : IsReg S f) (e : ∀ y ∈ S, g y = f y) : IsReg S g := by
  obtain ⟨p, q, h⟩ := h; exact ⟨p, q, fun y hy => ⟨(h y hy).1, by rw [e y hy, (h y hy).2]⟩⟩

theorem isReg_poly (p : MvPolynomial s ℚ) : IsReg S fun y => ev y p := ⟨p, 1, fun y _ => by simp [ev]⟩

theorem isReg_const (a : ℚ) : IsReg S fun _ => (a : ℝ) := (isReg_poly (S := S) (C a)).congr fun y _ => by simp

theorem isReg_coord (i : s) : IsReg S fun y => y i := (isReg_poly (S := S) (X i)).congr fun y _ => by simp

theorem IsReg.add {f g : (s → ℝ) → ℝ} (hf : IsReg S f) (hg : IsReg S g) : IsReg S fun y => f y + g y := by
  obtain ⟨p, q, h⟩ := hf; obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * q' + p' * q, q * q', fun y hy => ?_⟩
  obtain ⟨a, b⟩ := h y hy; obtain ⟨a', b'⟩ := h' y hy
  refine ⟨by rw [ev_mul]; exact mul_ne_zero a a', ?_⟩
  simp only [ev_add, ev_mul, b, b']; field_simp

theorem IsReg.mul {f g : (s → ℝ) → ℝ} (hf : IsReg S f) (hg : IsReg S g) : IsReg S fun y => f y * g y := by
  obtain ⟨p, q, h⟩ := hf; obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * p', q * q', fun y hy => ?_⟩
  obtain ⟨a, b⟩ := h y hy; obtain ⟨a', b'⟩ := h' y hy
  refine ⟨by rw [ev_mul]; exact mul_ne_zero a a', ?_⟩
  simp only [ev_mul, b, b']; field_simp

theorem IsReg.inv {f : (s → ℝ) → ℝ} (hf : IsReg S f) (h0 : ∀ y ∈ S, f y ≠ 0) : IsReg S fun y => (f y)⁻¹ := by
  obtain ⟨p, q, h⟩ := hf
  refine ⟨q, p, fun y hy => ?_⟩
  obtain ⟨a, b⟩ := h y hy
  have := h0 y hy
  exact ⟨fun e => this (by rw [b, e, zero_div]), by show (f y)⁻¹ = _; rw [b, inv_div]⟩

theorem IsReg.div {f g : (s → ℝ) → ℝ} (hf : IsReg S f) (hg : IsReg S g) (h0 : ∀ y ∈ S, g y ≠ 0) : IsReg S fun y => f y / g y :=
  (hf.mul (hg.inv h0)).congr fun _ _ => div_eq_mul_inv _ _

theorem IsReg.sub {f g : (s → ℝ) → ℝ} (hf : IsReg S f) (hg : IsReg S g) : IsReg S fun y => f y - g y :=
  (hf.add ((isReg_const (-1)).mul hg)).congr fun y _ => by push_cast; ring

theorem IsReg.pow {f : (s → ℝ) → ℝ} (hf : IsReg S f) (n : ℕ) : IsReg S fun y => f y ^ n := by
  induction n with
  | zero => exact (isReg_const 1).congr fun y _ => by simp
  | succ n ih => exact (ih.mul hf).congr fun y _ => pow_succ _ _

theorem IsReg.sum {ι : Type*} (T : Finset ι) {f : ι → (s → ℝ) → ℝ} (hf : ∀ i ∈ T, IsReg S (f i)) : IsReg S fun y => ∑ i ∈ T, f i y := by
  induction T using Finset.induction_on with
  | empty => exact (isReg_const 0).congr fun y _ => by simp
  | insert a T ha ih =>
    exact ((hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr fun y _ => Finset.sum_insert ha

/-- a polynomial in regular functions is regular -/
theorem isReg_comp {t : Type*} (G : MvPolynomial t ℚ) {F : (s → ℝ) → t → ℝ} (hF : ∀ i, IsReg S fun y => F y i) : IsReg S fun y => ev (F y) G := by
  induction G using MvPolynomial.induction_on with
  | C a => exact (isReg_const a).congr fun y _ => by simp
  | add p q hp hq => exact (hp.add hq).congr fun y _ => ev_add _ _ _
  | mul_X p i hp => exact (hp.mul (hF i)).congr fun y _ => by rw [ev_mul, ev_X]

end

theorem ev_rename' {s t : Type*} (g : s → t) (z : t → ℝ) (f : MvPolynomial s ℚ) : ev z (rename g f) = ev (fun i => z (g i)) f := by
  unfold ev; rw [aeval_rename]; rfl

/-- SOURCE:  "Let S be a basic set and let f_1,..,f_s be regular functions on S with values in
(0,1).  There are finitely many names 1,..,n_0, finitely many equations of the forms x_i + x_j = x_l + g (g in {0,1}), 2(x_j+3) = (x_i+2)^2, and a
bijection y -> x(y) from S to the set of all solutions x in (0,1)^{n_0}, regular in both directions, such that each f_l(y) is one of the coordinates
x_i(y), and such that |x_i - 2/3| < 1/1000 in each equation of the second form, for each solution."
HAND PROOF.  Let f_l = p_l/q_l with q_l without a zero on S.  The graph Gamma = {(y,t) : y in S, q_l(y) t_l = p_l(y)} is a basic set, and on it the
coordinates t_l are in (0,1).  By the theorem `basic_sys` (scale all quantities by t = 1/(1+sum y_i^2), write sums with constants, write a
product by squares, write a square by the one rule 2(x'+3) = (x+2)^2 at x = 2/3 + a) Gamma is the set of all solutions of a system of the two kinds,
every t_l is a coordinate, every name is P(y,t)/(1+sum y_i^2)^e, and y_i = (v_a - v_o)/(v_b - v_o) with v_b > v_o at each solution.  The projection of
Gamma to S is a bijection with the inverse y -> (y, f(y)).  So the names are polynomials in regular functions divided by a regular function without a
zero, that is, regular on S, and the inverse is regular on the set of solutions.
FIDELITY.  `Basic E H` is the basic set of the equations f = 0 (f in E) and inequalities f > 0 (f in H), with rational coefficients, in the variables of
any finite index set s.  S may be empty here.  `IsReg` is the paper's definition word for
word (one quotient, no zero of the denominator on the set).  `X` is y -> x(y), `Y` is its inverse; both directions are regular coordinate by coordinate.
`Solutions L Q` has all solutions in (0,1)^n.  The number g is a natural number that is 0 or 1.  No difference to the paper. -/
theorem st_basic {s k : Type*} [Fintype s] [Fintype k] (E H : Finset (MvPolynomial s ℚ)) (f : k → (s → ℝ) → ℝ)
    (hf : ∀ l, IsReg (Basic E H) (f l)) (h01 : ∀ l, ∀ y ∈ Basic E H, 0 < f l y ∧ f l y < 1) :
    ∃ (n : ℕ) (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) (X : (s → ℝ) → Fin n → ℝ) (Y : (Fin n → ℝ) → s → ℝ),
      (∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1) ∧
      Set.BijOn X (Basic E H) (Solutions L Q) ∧ Set.InvOn Y X (Basic E H) (Solutions L Q) ∧
      (∀ i, IsReg (Basic E H) fun y => X y i) ∧ (∀ j, IsReg (Solutions L Q) fun x => Y x j) ∧
      (∀ l, ∃ i, ∀ y ∈ Basic E H, f l y = X y i) ∧
      ∀ x ∈ Solutions L Q, ∀ r ∈ Q, |x r.1 - 2 / 3| < 1 / 1000 := by
  choose p q hpq using hf
  let E' : Finset (MvPolynomial (s ⊕ k) ℚ) := E.image (rename Sum.inl) ∪ Finset.univ.image fun l => rename Sum.inl (q l) * MvPolynomial.X (Sum.inr l) + -rename Sum.inl (p l)
  let H' : Finset (MvPolynomial (s ⊕ k) ℚ) := H.image (rename Sum.inl)
  have G : ∀ z : s ⊕ k → ℝ, z ∈ Basic E' H' ↔ (fun i => z (Sum.inl i)) ∈ Basic E H ∧ ∀ l, z (Sum.inr l) = f l (fun i => z (Sum.inl i)) := by
    intro z
    constructor
    · rintro ⟨u, w⟩
      have m : (fun i => z (Sum.inl i)) ∈ Basic E H :=
        ⟨fun g hg => by rw [← ev_rename']; exact u _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)),
          fun g hg => by rw [← ev_rename']; exact w _ (Finset.mem_image_of_mem _ hg)⟩
      refine ⟨m, fun l => ?_⟩
      have := u _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun l => rename Sum.inl (q l) * MvPolynomial.X (Sum.inr l) + -rename Sum.inl (p l)) (Finset.mem_univ l)))
      rw [ev_add, ev_neg, ev_mul, ev_X, ev_rename', ev_rename'] at this
      obtain ⟨a, b⟩ := hpq l _ m
      rw [b, eq_div_iff a]; linarith
    · rintro ⟨⟨u, w⟩, h⟩
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩
      · rcases Finset.mem_union.1 hg with hg | hg
        · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg; rw [ev_rename']; exact u g' hg'
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hg
          obtain ⟨a, b⟩ := hpq l _ ⟨u, w⟩
          rw [ev_add, ev_neg, ev_mul, ev_X, ev_rename', ev_rename', h l, b]; field_simp; ring
      · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg; rw [ev_rename']; exact w g' hg'
  let T : Finset (s ⊕ k) := Finset.univ.image Sum.inr
  have hT : ∀ i : s, (Sum.inl i : s ⊕ k) ∉ T := fun i hi => by obtain ⟨_, _, e⟩ := Finset.mem_image.1 hi; cases e
  obtain ⟨A, ok, Φ, P, e, o, b, a, c, h1, h2, h3, h4, -⟩ := basic_sys E' H' T (fun i hi z hz => by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨u, w⟩ := (G z).1 hz; rw [w l]; exact h01 l _ u)
  let F : (s → ℝ) → s ⊕ k → ℝ := fun y => Sum.elim y fun l => f l y
  have hF : ∀ y ∈ Basic E H, F y ∈ Basic E' H' := fun y hy => (G _).2 ⟨hy, fun _ => rfl⟩
  let L : List (Fin A.n × Fin A.n × Fin A.n × ℕ) := A.lin.map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.toNat)
  let Q : List (Fin A.n × Fin A.n) := A.sq.map fun r => (r.1, r.2.2)
  have hS : Solutions L Q = A.Sol := by
    ext v
    constructor
    · rintro ⟨u, w, t⟩
      refine ⟨⟨u, fun r hr => ?_⟩, fun r hr => t _ (List.mem_map_of_mem hr)⟩
      have := w _ (List.mem_map_of_mem hr)
      rcases ok.g01 r hr with g | g <;> simp only [g] at this ⊢ <;> simpa using this
    · rintro ⟨⟨u, w⟩, t⟩
      refine ⟨u, fun r hr => ?_, fun r hr => ?_⟩
      · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
        have := w _ hr'
        rcases ok.g01 r hr' with g | g <;> simp only [g] at this ⊢ <;> simpa using this
      · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
        exact t _ hr'
  let X : (s → ℝ) → Fin A.n → ℝ := fun y j => ev (F y) (P j) / Nr T (F y) ^ e j
  let Y : (Fin A.n → ℝ) → s → ℝ := fun v i => (v (a (Sum.inl i)) - v o) / (v b - v o)
  have hX : ∀ y (hy : y ∈ Basic E H), X y = (Φ ⟨F y, hF y hy⟩).1 := fun y hy => funext fun j => (h1 ⟨F y, hF y hy⟩ j).symm
  have hY : ∀ v (hv : v ∈ A.Sol) (i : s), Y v i = (Φ.symm ⟨v, hv⟩).1 (Sum.inl i) := fun v hv i => (h3 ⟨v, hv⟩ _ (hT i)).symm
  have mX : Set.MapsTo X (Basic E H) A.Sol := fun y hy => by rw [hX y hy]; exact (Φ _).2
  have mY : Set.MapsTo Y A.Sol (Basic E H) := fun v hv => by
    have : Y v = fun i => (Φ.symm ⟨v, hv⟩).1 (Sum.inl i) := funext (hY v hv)
    rw [this]; exact ((G _).1 (Φ.symm ⟨v, hv⟩).2).1
  have YX : Set.LeftInvOn Y X (Basic E H) := fun y hy => by
    funext i
    rw [hY _ (mX hy)]
    have : (⟨X y, mX hy⟩ : A.Sol) = Φ ⟨F y, hF y hy⟩ := Subtype.ext (hX y hy)
    rw [this, Φ.symm_apply_apply]; rfl
  have XY : Set.RightInvOn Y X A.Sol := fun v hv => by
    rw [hX _ (mY hv)]
    have : (⟨F (Y v), hF _ (mY hv)⟩ : Basic E' H') = Φ.symm ⟨v, hv⟩ := by
      apply Subtype.ext
      have e1 : (fun i => (Φ.symm ⟨v, hv⟩).1 (Sum.inl i)) = Y v := funext fun i => (hY v hv i).symm
      funext i
      rcases i with i | l
      · exact hY v hv i
      · have := ((G _).1 (Φ.symm ⟨v, hv⟩).2).2 l
        rw [e1] at this; exact this.symm
    rw [this, Φ.apply_symm_apply]
  have rF : ∀ i, IsReg (Basic E H) fun y => F y i := by
    rintro (i | l)
    · exact isReg_coord i
    · exact ⟨p l, q l, hpq l⟩
  refine ⟨A.n, L, Q, X, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    rcases ok.g01 r hr' with g | g <;> simp [g]
  · rw [hS]; exact Set.InvOn.bijOn ⟨YX, XY⟩ mX mY
  · rw [hS]; exact ⟨YX, XY⟩
  · intro j
    refine (isReg_comp (P j) rF).div (IsReg.pow ?_ _) fun y _ => (pow_pos (Nr_pos T _) _).ne'
    exact (isReg_const 1).add (IsReg.sum _ fun i _ => (rF i).pow 2) |>.congr fun y _ => by push_cast; rfl
  · intro i
    rw [hS]
    exact ((isReg_coord _).sub (isReg_coord _)).div ((isReg_coord _).sub (isReg_coord _)) fun v hv => (sub_pos.2 (h2 ⟨v, hv⟩)).ne'
  · intro l
    refine ⟨c (Sum.inr l), fun y hy => ?_⟩
    have := h4 (Φ ⟨F y, hF y hy⟩) (Sum.inr l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))
    rw [Φ.symm_apply_apply] at this
    rw [hX y hy, ← this]; rfl
  · intro v hv r hr
    rw [hS] at hv
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    exact ok.near v hv r hr'

end PL.M1
