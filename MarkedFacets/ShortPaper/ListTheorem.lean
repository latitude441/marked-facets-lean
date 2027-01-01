/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Main
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Every non-empty basic set is the realization space of a 4-polytope, by one list of caps

=== HAND PROOF
A system A is a list of sum equations and square equations in unknowns between 0 and 1. The list of caps for A is `PT4.Gf.lay` (Section 7 of the paper), and the vertices of the 4-polytope are the columns, the rows and the caps.
(1) `cf`, `cf_eq`: two determinants of five vertices give the column number t by one formula in the coordinates of a realization; the factors of the vertices cancel. `dd_scale` says how a determinant changes under a linear map and positive factors.
(2) `Qc_P`: the coordinates of the model polytope at y are in each class of functions, closed under sums, products and inverses, that has the columns and the coefficients of the caps.
(3) `engine_cls`: the classes of the realizations are the points y. The inverse map takes y to the class of the model at y. It is injective because the columns are determined by the class, and onto by the completion theorem of the library (`PT4.Eng.Input`).
(4) `input_bireg`: by (1) the point is a regular function of the coordinates of a realization, and by (2) the model is a regular function of the point. So the bijection is regular in both directions.
(5) `sys_space`: apply (4) to the list of A. Each unknown is a column minus an integer.
(6) `basic_is_space`: by `PT4.Ari.basic_sys` a basic set is homeomorphic to the solutions of a system, regular in both directions; compose with (5). A bijection that is regular in both directions is a homeomorphism for the quotient topology, and it keeps the fields (`Biregular.fields`).

=== STATEMENTS
`PT4.Topo.basic_is_space`: for a non-empty basic set S in finitely many variables and a natural number N there are a 4-polytope v with more than N vertices and a homeomorphism from the space of its classes onto S, regular in both directions, such that a class is over a subfield L of the real numbers if and only if its point has all coordinates in L.
FIDELITY. This is Theorem 1(i) of the paper for d = 4, with the printed list of caps and the printed sizes. Classes are classes with names. S must not be empty. No bound for the number of vertices is stated.
SOURCE. Theorem 1(i) of the paper "Realization spaces of four-dimensional polytopes".
-/

/-! ## From PUCLASSESEXISTU -/

section

namespace PT4.Cls

export PT4.Arith (Inc Good)

export PT4.Red (T)

end PT4.Cls

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-- (I4) is one more condition -/
theorem Sys0.of {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell} (hA : ArithSys N1 M1 X C) : Sys0 N1 M1 X C :=
  ⟨hA.hX, hA.ell, hA.I1, hA.I2hole, hA.I2, hA.I3⟩

end PT4.Cls

end

/-! ## From PUUNIVERSALCOLU -/

section

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Topo

/-- the determinant of the homogeneous vectors of five vertices -/
def dd {V : Type} (w : V → Fin 4 → ℝ) (s : Fin 5 → V) : ℝ := Matrix.det fun i j => (Fin.cons 1 (w (s i)) : Fin 5 → ℝ) j

theorem dd_scale {V : Type} {w : V → Fin 4 → ℝ} {g : V → Fin 5 → ℝ} (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (ρ : V → ℝ) (h : ∀ x, g x = ρ x • Ψ ((1 : ℝ), w x)) :
    ∃ δ : ℝ, δ ≠ 0 ∧ ∀ s : Fin 5 → V, Matrix.det (fun i j => g (s i) j) = δ * (∏ i, ρ (s i)) * dd w s := by
  let ιo : (Fin 5 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 4 → ℝ) := (Fin.consLinearEquiv ℝ (fun _ : Fin 5 => ℝ)).symm
  let f : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) := ιo.trans Ψ
  have hf : ∀ u : Fin 4 → ℝ, f (Fin.cons 1 u) = Ψ (1, u) := fun u => by
    show Ψ (ιo _) = _
    congr 1
  let A := LinearMap.toMatrix' f.toLinearMap
  have hA : ∀ u, A.mulVec u = f u := fun u => LinearMap.toMatrix'_mulVec f.toLinearMap u
  refine ⟨A.det, ?_, fun s => ?_⟩
  · have : LinearMap.det f.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' f).ne_zero
    rwa [← LinearMap.det_toMatrix'] at this
  · let U : Matrix (Fin 5) (Fin 5) ℝ := fun i j => (Fin.cons 1 (w (s i)) : Fin 5 → ℝ) j
    have e : (fun i j => g (s i) j : Matrix (Fin 5) (Fin 5) ℝ) = Matrix.of fun i j => ρ (s i) * (U * A.transpose) i j := by
      ext i j
      rw [h, ← hf, ← hA]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, U]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e, Matrix.det_mul_column, Matrix.det_mul, Matrix.det_transpose]
    show _ = _ * _ * U.det
    ring

theorem det5 (p q p' q' : ℝ) : Matrix.det (![![p, -q, 1, 0, 0], ![p', -q', 1, 0, 0], uu ((0 : ℕ) : ℝ), uu ((1 : ℕ) : ℝ), uu ((2 : ℕ) : ℝ)] : Matrix (Fin 5) (Fin 5) ℝ) = 4 * (q' - q) := by
  have u0 : uu ((0 : ℕ) : ℝ) = ![0, 0, 0, -1, 1] := by ext i; fin_cases i <;> simp [uu]
  have u1 : uu ((1 : ℕ) : ℝ) = ![2, 0, 0, -3, 1] := by ext i; fin_cases i <;> simp [uu] <;> norm_num
  have u2 : uu ((2 : ℕ) : ℝ) = ![6, 0, 0, -5, 1] := by ext i; fin_cases i <;> simp [uu] <;> norm_num
  rw [u0, u1, u2]
  change Matrix.det !![p, -q, 1, 0, 0; p', -q', 1, 0, 0; 0, 0, 0, -1, 1; 2, 0, 0, -3, 1; 6, 0, 0, -5, 1] = _
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem q_alg {q δ rt r0 r1 r2 R A B C D : ℝ} (h1 : 0 < rt) (h2 : 0 < r0) (h3 : 0 < r1) (h4 : 0 < r2) (h5 : 0 < R) (h6 : δ ≠ 0)
    (hA : 4 * (1 - q) = δ * (rt * r0 * R) * A) (hB : 4 * (3 - 5) = δ * (r2 * r1 * R) * B) (hC : 4 * (3 - q) = δ * (rt * r1 * R) * C) (hD : 4 * (1 - 5) = δ * (r2 * r0 * R) * D) :
    2 * (A * B) - C * D ≠ 0 ∧ q = (6 * (A * B) - C * D) / (2 * (A * B) - C * D) := by
  set K := δ ^ 2 * (rt * r0 * r1 * r2 * R ^ 2) with hK
  have K0 : K ≠ 0 := mul_ne_zero (pow_ne_zero _ h6) (by positivity)
  have e1 : K * (A * B) = (4 * (1 - q)) * (4 * (3 - 5)) := by rw [hA, hB, hK]; ring
  have e2 : K * (C * D) = (4 * (3 - q)) * (4 * (1 - 5)) := by rw [hC, hD, hK]; ring
  have e3 : K * (2 * (A * B) - C * D) = 128 := by linear_combination 2 * e1 - e2
  have e4 : 2 * (A * B) - C * D ≠ 0 := fun h => by rw [h, mul_zero] at e3; norm_num at e3
  refine ⟨e4, ?_⟩
  rw [eq_div_iff e4]
  apply mul_left_cancel₀ K0
  linear_combination q * e3 - 6 * e1 + e2

section

variable {κ : Type} {n m : ℕ} [NeZero n] [NeZero m]

/-- the column sides t, a and the row sides 0, 1, 2 -/
def cs (n m : ℕ) (κ : Type) (t a : ℕ) : Fin 5 → ZMod n ⊕ ZMod m ⊕ κ :=
  ![.inl (t : ZMod n), .inl (a : ZMod n), .inr (.inl ((0 : ℕ) : ZMod m)), .inr (.inl ((1 : ℕ) : ZMod m)), .inr (.inl ((2 : ℕ) : ZMod m))]

/-- denominator and numerator of the sum of the columns t, t+1 -/
def dn (w : ZMod n ⊕ ZMod m ⊕ κ → Fin 4 → ℝ) (t : ℕ) : ℝ := 2 * (dd w (cs n m κ t 0) * dd w (cs n m κ 2 1)) - dd w (cs n m κ t 1) * dd w (cs n m κ 2 0)

def nu (w : ZMod n ⊕ ZMod m ⊕ κ → Fin 4 → ℝ) (t : ℕ) : ℝ := 6 * (dd w (cs n m κ t 0) * dd w (cs n m κ 2 1)) - dd w (cs n m κ t 1) * dd w (cs n m κ 2 0)

/-- THE COLUMNS FROM A REALIZATION: one formula -/
noncomputable def cf (w : ZMod n ⊕ ZMod m ⊕ κ → Fin 4 → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => nu w t / dn w t - cf w t

omit [NeZero n] [NeZero m] in

theorem gvec_row (hm : 5 ≤ m) (f : ℕ → ℝ) (E : κ → Ell) {r : ℕ} (hr : r ≤ 3) : gvec n m f (fun k => (k : ℝ)) E (.inr (.inl (r : ZMod m))) = uu (r : ℝ) := by
  simp only [gvec, side, ZMod.val_cast_of_lt (show r < m by omega)]
  rw [ite_eq_left (by omega)]
  push_cast
  rfl

omit [NeZero n] [NeZero m] in

theorem gvec_col (f : ℕ → ℝ) (E : κ → Ell) {t : ℕ} (ht : t + 1 < n) :
    gvec n m f (fun k => (k : ℝ)) E (.inl (t : ZMod n)) = ![f t * f (t + 1), -(f t + f (t + 1)), 1, 0, 0] := by
  simp only [gvec, side, ZMod.val_cast_of_lt (show t < n by omega)]
  rw [ite_eq_left (by omega)]
  rfl

theorem gdet (hm : 5 ≤ m) (f : ℕ → ℝ) (E : κ → Ell) {t a : ℕ} (ht : t + 1 < n) (ha : a + 1 < n) :
    Matrix.det (fun i j => gvec n m f (fun k => (k : ℝ)) E (cs n m κ t a i) j) = 4 * ((f a + f (a + 1)) - (f t + f (t + 1))) := by
  rw [← det5 (f t * f (t + 1)) (f t + f (t + 1)) (f a * f (a + 1)) (f a + f (a + 1))]
  congr 1
  funext i
  fin_cases i
  · exact gvec_col f E ht
  · exact gvec_col f E ha
  · exact gvec_row hm f E (r := 0) (by omega)
  · exact gvec_row hm f E (r := 1) (by omega)
  · exact gvec_row hm f E (r := 2) (by omega)

theorem q_eq (hn : 5 ≤ n) (hm : 5 ≤ m) {f : ℕ → ℝ} (h : ∀ t : ℕ, t ≤ 4 → f t = t) {E : κ → Ell} {w : ZMod n ⊕ ZMod m ⊕ κ → Fin 4 → ℝ}
    (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (ρ : ZMod n ⊕ ZMod m ⊕ κ → ℝ) (hρ : ∀ x, 0 < ρ x)
    (H : ∀ x, gvec n m f (fun k => (k : ℝ)) E x = ρ x • Ψ ((1 : ℝ), w x)) {t : ℕ} (ht : t + 1 < n) : dn w t ≠ 0 ∧ f t + f (t + 1) = nu w t / dn w t := by
  obtain ⟨δ, δ0, hδ⟩ := dd_scale Ψ ρ H
  have q0 : f 0 + f (0 + 1) = 1 := by rw [h 0 (by omega), h (0 + 1) (by omega)]; norm_num
  have q1 : f 1 + f (1 + 1) = 3 := by rw [h 1 (by omega), h (1 + 1) (by omega)]; norm_num
  have q2 : f 2 + f (2 + 1) = 5 := by rw [h 2 (by omega), h (2 + 1) (by omega)]; norm_num
  have pr : ∀ a b, (∏ i, ρ (cs n m κ a b i)) = ρ (.inl (a : ZMod n)) * ρ (.inl (b : ZMod n)) * (ρ (.inr (.inl ((0 : ℕ) : ZMod m))) * ρ (.inr (.inl ((1 : ℕ) : ZMod m))) * ρ (.inr (.inl ((2 : ℕ) : ZMod m)))) := by
    intro a b
    simp only [cs, Fin.prod_univ_five, Matrix.cons_val]
    ring
  have a1 := (gdet hm f E ht (show 0 + 1 < n by omega)).symm.trans (hδ _)
  have a2 := (gdet hm f E (show 2 + 1 < n by omega) (show 1 + 1 < n by omega)).symm.trans (hδ _)
  have a3 := (gdet hm f E ht (show 1 + 1 < n by omega)).symm.trans (hδ _)
  have a4 := (gdet hm f E (show 2 + 1 < n by omega) (show 0 + 1 < n by omega)).symm.trans (hδ _)
  rw [pr, q0] at a1
  rw [pr, q1, q2] at a2
  rw [pr, q1] at a3
  rw [pr, q0, q2] at a4
  exact q_alg (hρ _) (hρ _) (hρ _) (hρ _) (mul_pos (mul_pos (hρ _) (hρ _)) (hρ _)) δ0 a1 a2 a3 a4

theorem cf_eq (hn : 5 ≤ n) (hm : 5 ≤ m) {f : ℕ → ℝ} (h : ∀ t : ℕ, t ≤ 4 → f t = t) {E : κ → Ell} {w : ZMod n ⊕ ZMod m ⊕ κ → Fin 4 → ℝ}
    (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (ρ : ZMod n ⊕ ZMod m ⊕ κ → ℝ) (hρ : ∀ x, 0 < ρ x)
    (H : ∀ x, gvec n m f (fun k => (k : ℝ)) E x = ρ x • Ψ ((1 : ℝ), w x)) : ∀ t, t < n → f t = cf w t := by
  intro t
  induction t with
  | zero => intro _; rw [h 0 (by omega)]; simp [cf]
  | succ t ih =>
    intro ht
    rw [cf, ← (q_eq hn hm h Ψ ρ hρ H ht).2, ← ih (by omega)]; ring

omit [NeZero n] [NeZero m] in

/-- the formula is in each class of functions that has the coordinates -/
theorem cf_P {Z : Type} {P : (Z → ℝ) → Prop} (hP : Alg P) {W : Z → ZMod n ⊕ ZMod m ⊕ κ → Fin 4 → ℝ} (hW : ∀ x j, P fun z => W z x j) (h0 : ∀ z t, t + 1 < n → dn (W z) t ≠ 0) :
    ∀ t, t < n → P fun z => cf (W z) t := by
  have d : ∀ s, P fun z => dd (W z) s := fun s => hP.det fun i j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hP.one
    · simpa using hW (s i) j
  have two : P fun _ => (2 : ℝ) := by simpa using hP.rat 2
  have six : P fun _ => (6 : ℝ) := by simpa using hP.rat 6
  intro t
  induction t with
  | zero => intro _; exact hP.zero
  | succ t ih =>
    intro ht
    exact hP.sub (hP.div (hP.sub (hP.mul six (hP.mul (d _) (d _))) (hP.mul (d _) (d _))) (hP.sub (hP.mul two (hP.mul (d _) (d _))) (hP.mul (d _) (d _))) fun z => h0 z t ht) (ih (by omega))

end

end PT4.Topo

end

/-! ## From PUUNIVERSALTOPU -/

section

namespace PT4.Topo

export PT4.Red (T)

end PT4.Topo

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Topo

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

/-- the coordinates of the model as quotients -/
theorem Qc_form {ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell} (hA : Sys0 N1 M1 X C) (h : X.card = c) (v : VV ι N1 M1 c) :
    open Classical in
    (∑ t : ZMod (N1 + c + 100 + 1), ∑ r : ZMod (mm M1), if okc N1 M1 c X C t r then T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (gv N1 M1 c X C v) else 0) ≠ 0 ∧
    ∀ j, Qc N1 M1 c X C h v j = gv N1 M1 c X C v j.succ /
      ∑ t : ZMod (N1 + c + 100 + 1), ∑ r : ZMod (mm M1), if okc N1 M1 c X C t r then T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (gv N1 M1 c X C v) else 0 := by
  classical
  subst h
  have o : ∀ t r, okc N1 M1 X.card X C t r ↔ ok N1 M1 X C t r := fun t r => forall_congr' fun κ => by rw [EE_cap]; exact Iff.rfl
  have e : (∑ t : ZMod (N1 + X.card + 100 + 1), ∑ r : ZMod (mm M1), if okc N1 M1 X.card X C t r then T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (gv N1 M1 X.card X C v) else 0) = hgt N1 M1 X C (vec N1 M1 X C v) := by
    unfold hgt
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
    rw [gv_vec]
    by_cases k : ok N1 M1 X C t r
    · rw [ite_eq_left k, ite_eq_left ((o t r).2 k)]; rfl
    · rw [ite_eq_right k, ite_eq_right fun q => k ((o t r).1 q)]
  rw [e, gv_vec]
  exact ⟨(vec_pos hA v).ne', fun j => rfl⟩

section

variable {Y ι : Type} [Finite ι] {N1 M1 c : ℕ} {X : Y → Finset ℝ} {C : Y → ι → Ell}

omit [Finite ι] in

/-- the caps C0 -/
theorem EE_P (h : PT4.Eng.Input N1 M1 c X C) {P : (Y → ℝ) → Prop} (hP : Alg P) (hc : ∀ t, t < N1 + c + 100 + 1 → P fun y => col N1 (X y) t) (hC : ∀ i, EP P fun y => C y i) :
    ∀ κ, EP P fun y => EE N1 M1 c (X y) (C y) κ := by
  have lt : ∀ y a b, a < b → b < N1 + c + 100 + 1 → col N1 (X y) a < col N1 (X y) b := fun y a b hab hb =>
    col_mono (h.sys y).hX hab (by simp only [nn, h.card y]; exact hb)
  have ct : ∀ r : ℝ, r ∈ (algebraMap ℚ ℝ).fieldRange → P fun _ => r := fun r hr => hP.const hr
  rintro (i | ⟨d, hd⟩)
  · exact hC i
  · show EP P fun y => cap0 N1 M1 (X y) d
    rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _
    case cdom =>
      obtain ⟨h1, h2⟩ : 1 ≤ t ∧ t ≤ N1 + c + 99 := hd
      have p0 := hc (t - 1) (by omega)
      have p1 := hc t (by omega)
      have p2 := hc (t + 1) (by omega)
      have k : ∀ y, (col N1 (X y) t - col N1 (X y) (t - 1)) * (col N1 (X y) (t + 1) - col N1 (X y) t) ≠ 0 := fun y =>
        (mul_pos (sub_pos.2 (lt y _ _ (by omega) (by omega))) (sub_pos.2 (lt y _ _ (by omega) (by omega)))).ne'
      have pk := hP.mul (hP.sub p1 p0) (hP.sub p2 p1)
      have four : P fun _ => (4 : ℝ) := by simpa using hP.nat 4
      have two : P fun _ => (2 : ℝ) := by simpa using hP.nat 2
      simp only [cap0, h.card]
      refine ⟨hP.div hP.one pk k, ct _ ?_, hP.add (hP.div (hP.pow (hP.sub p2 p0) 2) (hP.mul four pk) fun y => mul_ne_zero (by norm_num) (k y)) (ct _ ?_), hP.div (hP.add p0 p2) two fun _ => by norm_num, ct _ ?_⟩ <;>
      repeat' first | apply natCast_mem | apply ofNat_mem | apply one_mem | apply div_mem | apply add_mem
    all_goals
      constructor <;> refine ct _ ?_ <;> (try dsimp only [cap0, eD, eD', eX, eX']) <;>
      repeat' first | apply natCast_mem | apply ofNat_mem | apply one_mem | apply div_mem | apply add_mem

omit [Finite ι] in

theorem gv_P (h : PT4.Eng.Input N1 M1 c X C) {P : (Y → ℝ) → Prop} (hP : Alg P) (hc : ∀ t, t < N1 + c + 100 + 1 → P fun y => col N1 (X y) t) (hC : ∀ i, EP P fun y => C y i) (v : VV ι N1 M1 c) (j : Fin 5) :
    P fun y => gv N1 M1 c (X y) (C y) v j := by
  have sd : ∀ (n : ℕ) (f : Y → ℕ → ℝ), (∀ t, t < n → P fun y => f y t) → ∀ t, t < n → ∀ k : Fin 3, P fun y => side n (f y) t k := by
    intro n f hf t ht k
    unfold side
    by_cases q : t + 1 < n
    · simp only [q, ite_true]
      fin_cases k
      · exact hP.mul (hf _ ht) (hf _ q)
      · exact hP.neg (hP.add (hf _ ht) (hf _ q))
      · exact hP.one
    · simp only [q, ite_false]
      fin_cases k
      · exact hP.neg (hP.mul (hf _ ht) (hf 0 (by omega)))
      · exact hP.add (hf _ ht) (hf 0 (by omega))
      · exact hP.neg hP.one
  rcases v with t | r | κ
  · have s := sd _ (fun y => col N1 (X y)) hc t.val (ZMod.val_lt t)
    fin_cases j
    exacts [s 0, s 1, s 2, hP.zero, hP.zero]
  · have s := sd (mm M1) (fun _ k => (k : ℝ)) (fun t _ => hP.nat t) r.val (ZMod.val_lt r)
    fin_cases j
    exacts [s 0, hP.zero, hP.zero, s 1, s 2]
  · exact (EE_P h hP hc hC κ).vec hP j

/-- THE COORDINATES OF THE POLYTOPES Q y are in each class of functions that has the columns and the cap coefficients -/
theorem Qc_P (h : PT4.Eng.Input N1 M1 c X C) {P : (Y → ℝ) → Prop} (hP : Alg P) (hc : ∀ t, t < N1 + c + 100 + 1 → P fun y => col N1 (X y) t) (hC : ∀ i, EP P fun y => C y i) (v : VV ι N1 M1 c) (j : Fin 4) :
    P fun y => Qc N1 M1 c (X y) (C y) (h.card y) v j := by
  classical
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y0⟩⟩
  · have := hP.zero
    convert this using 1
  have g := gv_P h hP hc hC v
  have o : ∀ y t r, okc N1 M1 c (X y) (C y) t r ↔ okc N1 M1 c (X y0) (C y0) t r := fun y t r => okc_same (h.same y y0) t r
  have q := fun y => Qc_form (h.sys y) (h.card y) v
  simp only [o] at q
  simp only [fun y => (q y).2 j]
  refine hP.div (g _) (hP.sum _ fun t _ => hP.sum _ fun r _ => ?_) fun y => (q y).1
  by_cases k : okc N1 M1 c (X y0) (C y0) t r
  · simp only [k, ite_true, T, pt]
    have a := hc t.val (ZMod.val_lt t)
    exact hP.add (hP.add (hP.add (hP.add (g 0) (hP.mul a (g 1))) (hP.mul (hP.pow a 2) (g 2))) (hP.mul (hP.nat _) (g 3))) (hP.mul (hP.pow (hP.nat _) 2) (g 4))
  · simp only [k, ite_false]; exact hP.zero

/-- THE ENGINE WITH THE SPACE OF CLASSES. y0 is any point, v = Q y0. There is a bijection Θ from the classes with names of v to Y, with the section y ↦ Q y, such that: the class c is over L exactly if all columns of the
point Θ c are in L; and for EVERY realization w of v the columns of the point Θ(class of w) are the numbers cf w t (one formula, quotients of polynomials over ℚ without zeros of the denominators, `cf_P`). -/
theorem engine_cls (h : PT4.Eng.Input N1 M1 c X C) (y0 : Y) :
    ∃ (Θ : Cls (Qc N1 M1 c (X y0) (C y0) (h.card y0)) ≃ Y) (W : Y → Real (Qc N1 M1 c (X y0) (C y0) (h.card y0))),
      (∀ y, (W y).1 = Qc N1 M1 c (X y) (C y) (h.card y)) ∧ (∀ y, cl (W y) = Θ.symm y) ∧
      (∀ (k : Cls (Qc N1 M1 c (X y0) (C y0) (h.card y0))) (L : Subfield ℝ), Over k L ↔ ∀ x ∈ X (Θ k), x ∈ L) ∧
      ∀ w : Real (Qc N1 M1 c (X y0) (C y0) (h.card y0)), (∀ t, t < N1 + c + 100 + 1 → col N1 (X (Θ (cl w))) t = cf w.1 t) ∧ ∀ t, t + 1 < N1 + c + 100 + 1 → dn w.1 t ≠ 0 := by
  let fV : Fintype (VV ι N1 M1 c) := Fintype.ofFinite _
  let W : Y → Real (Qc N1 M1 c (X y0) (C y0) (h.card y0)) := fun y => ⟨Qc N1 M1 c (X y) (C y) (h.card y), poly_c (h.sys y) _, comb (h.sys y0) (h.sys y) _ _ (h.grid y0) (h.grid y) (h.same y0 y)⟩
  have inj : Function.Injective fun y => cl (W y) := fun y y' e => h.eq_of_proj (cl_eq.1 e)
  have ex : ∀ w : Real (Qc N1 M1 c (X y0) (C y0) (h.card y0)), ∃ y, IsProjIso (W y).1 w.1 (Equiv.refl _) := fun w =>
    realize X C h.sys h.card h.same y0 (h.rigid y0) w.1 (Equiv.refl _) w.2.2
  have sur : Function.Surjective fun y => cl (W y) := fun k => by
    obtain ⟨w, rfl⟩ := cl_surj k
    obtain ⟨y, hy⟩ := ex w
    exact ⟨y, cl_eq.2 hy⟩
  let Θ := (Equiv.ofBijective _ ⟨inj, sur⟩).symm
  have hΘ : ∀ y, cl (W y) = Θ.symm y := fun y => rfl
  have hq : ∀ w, IsProjIso (W (Θ (cl w))).1 w.1 (Equiv.refl _) := fun w => cl_eq.1 (by rw [hΘ, Equiv.symm_apply_apply])
  refine ⟨Θ, W, fun _ => rfl, hΘ, fun k L => ⟨?_, fun hL => ⟨W (Θ k), by rw [hΘ, Equiv.symm_apply_apply], Qc_in (h.sys _) (h.card _) L hL⟩⟩, fun w => ?_⟩
  · rintro ⟨w, rfl, hw⟩
    exact PT4.Eng.down_c (h.sys _) (h.card _) (hq w) L hw
  · obtain ⟨g, k, hg⟩ := hq w
    obtain ⟨θ, ρ, hθ⟩ := chart_c (h.sys (Θ (cl w))) (h.card _)
    have H : ∀ x, gvec (N1 + c + 100 + 1) (mm M1) (col N1 (X (Θ (cl w)))) (fun k => (k : ℝ)) (EE N1 M1 c (X (Θ (cl w))) (C (Θ (cl w)))) x = (ρ x * k x) • (g.symm.trans θ) ((1 : ℝ), w.1 x) := fun x => by
      have a := (hg x).2
      rw [← LinearEquiv.eq_symm_apply, map_smul] at a
      have b := (hθ x).2
      rw [show ((1 : ℝ), Qc N1 M1 c (X (Θ (cl w))) (C (Θ (cl w))) (h.card _) x) = k x • g.symm ((1 : ℝ), w.1 x) from a, map_smul, smul_smul] at b
      exact b
    have pp : ∀ x, 0 < ρ x * k x := fun x => mul_pos (hθ x).1 (hg x).1
    have n5 : 5 ≤ N1 + c + 100 + 1 := by omega
    have m5 : 5 ≤ mm M1 := by simp only [mm]; omega
    exact ⟨cf_eq n5 m5 (h.small _) _ _ pp H, fun t ht => (q_eq n5 m5 (h.small _) _ _ pp H ht).1⟩

end

end PT4.Topo

end

/-! ## From PUUNIVERSALU -/

section

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Topo

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

/-- a function that is regular in functions of the class is in the class -/
theorem Alg.reg {Y ν : Type} {P : (Y → ℝ) → Prop} (hP : Alg P) {co : Y → ν → ℝ} (h : ∀ n, P fun y => co y n) {f : Y → ℝ} (hf : Reg co f) : P f := by
  obtain ⟨p, q, hpq⟩ := hf
  have e : f = fun y => MvPolynomial.aeval (co y) p / MvPolynomial.aeval (co y) q := funext fun y => (hpq y).2
  rw [e]
  exact hP.div (hP.poly h p) (hP.poly h q) fun y => (hpq y).1

/-- a coordinate is regular -/
theorem reg_coord {Y ν : Type} (co : Y → ν → ℝ) (n : ν) : Reg co fun y => co y n := ⟨MvPolynomial.X n, 1, fun x => by simp⟩

/-- regularity goes along a map -/
theorem Reg.comp {Y Z ν : Type} {co : Y → ν → ℝ} {f : Y → ℝ} (h : Reg co f) (g : Z → Y) : Reg (fun z => co (g z)) fun z => f (g z) := by
  obtain ⟨p, q, h⟩ := h; exact ⟨p, q, fun z => h (g z)⟩

/-- THEOREM (B), regular form -/
theorem input_bireg {ν ι : Type} [Finite ι] {S : Set (ν → ℝ)} {N1 M1 c : ℕ} {X : S → Finset ℝ} {C : S → ι → Ell} (h : PT4.Eng.Input N1 M1 c X C)
    (hc : ∀ t, t < N1 + c + 100 + 1 → Reg (Subtype.val : S → ν → ℝ) fun y => col N1 (X y) t) (hC : ∀ i, EP (Reg (Subtype.val : S → ν → ℝ)) fun y => C y i)
    (back : ∀ n, ∃ t, t < N1 + c + 100 + 1 ∧ ∃ r : ℚ, ∀ y : S, y.1 n = col N1 (X y) t - r) (y0 : S) :
    ∃ Θ : Cls (Qc N1 M1 c (X y0) (C y0) (h.card y0)) ≃ S, Biregular Θ ∧
      ∀ y, ∃ w : Real (Qc N1 M1 c (X y0) (C y0) (h.card y0)), w.1 = Qc N1 M1 c (X y) (C y) (h.card y) ∧ Θ (cl w) = y := by
  obtain ⟨Θ, W, h1, h2, h3, h4⟩ := engine_cls h y0
  refine ⟨Θ, ⟨fun n => ?_, W, h2, fun x i => ?_⟩, fun y => ⟨W y, h1 y, by rw [h2, Equiv.apply_symm_apply]⟩⟩
  · obtain ⟨t, ht, r, hr⟩ := back n
    have e : (fun w : Real (Qc N1 M1 c (X y0) (C y0) (h.card y0)) => (Θ (cl w)).1 n) = fun w => cf w.1 t - r := funext fun w => by rw [hr, (h4 w).1 t ht]
    rw [e]
    have hP := alg_reg (coord (v := Qc N1 M1 c (X y0) (C y0) (h.card y0)))
    exact hP.sub (cf_P hP (fun x j => reg_coord _ (x, j)) (fun w => (h4 w).2) t ht) (hP.rat r)
  · have := Qc_P h (alg_reg _) hc hC x i
    simpa only [h1] using this

/-- THE SPACE OF CLASSES OF THE POLYTOPE OF A SYSTEM: homeomorphic to the solutions, regular over ℚ in both directions -/
theorem sys_space {A : PT4.Ari.Sys} (hA : A.Ok) (v0 : A.Sol) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (Θ : Cls v ≃ A.Sol), N < Fintype.card V ∧ IsPolytope v ∧ Biregular Θ := by
  let E := PT4.Gf.big A
  let val : A.Sol → PT4.Gf.In A → ℝ := fun v => PT4.Gf.ext A v.1
  have hv : ∀ y, E.Sl (val y) := fun y => (PT4.Gf.ext_sl hA y.2).1
  have O := PT4.Gf.lay_ok E N (PT4.Gf.big_ok hA)
  have hf : ∀ y, Fr (PT4.Gf.fv E (val y)) := fun y => PT4.Gf.fv_fr E (hv y).bd
  have inp : PT4.Eng.Input (PT4.Gf.lay E N).N1 (PT4.Gf.lay E N).M1 (PT4.Gf.lay E N).S.card (fun y => XS (PT4.Gf.lay E N).S (PT4.Gf.fv E (val y))) (fun y => (PT4.Gf.lay E N).C (PT4.Gf.fv E (val y))) :=
    PT4.Gf.lay_input E N (PT4.Gf.big_ok hA) val hv (fun y => (PT4.Gf.ext_sl hA y.2).2) (fun v v' q => Subtype.ext (funext fun i => congrFun q (.inl i)))
      fun x hx => by obtain ⟨v, h1, h2⟩ := PT4.Gf.sl_ext hx; exact ⟨⟨v, h1⟩, h2⟩
  have hP := alg_reg (Subtype.val : A.Sol → Fin A.n → ℝ)
  have hfr : ∀ p, Reg (Subtype.val : A.Sol → Fin A.n → ℝ) fun y => PT4.Gf.fv E (val y) p := fv_P hP E (ext_P hP fun j => reg_coord _ j)
  obtain ⟨Θ, h1, -⟩ := input_bireg inp (fun t ht => col_P hP O.slt hf hfr ht) (Dat_P hP O hf hfr) (fun n => by
    -- the column of the name n
    let p : ℕ := PT4.Gf.hp (I := PT4.Gf.In A) (.inl n)
    have hp : p ∈ (PT4.Gf.lay E N).S := PT4.Gf.pl_mem E N (.inl (.inl n, false))
    obtain ⟨t, t1, t2, t3⟩ := code_surj (hf v0) O.slt (y := 2 * (p : ℤ) + 1) (Or.inr ⟨p, hp, rfl⟩)
    have t1' : t < (PT4.Gf.lay E N).N1 + (PT4.Gf.lay E N).S.card + 100 + 1 := by simpa only [nn, card_XS (hf v0)] using t1
    refine ⟨t, t1', p, fun y => ?_⟩
    have a := (col_code (hf y) O.slt (t := t) (by simp only [nn, card_XS (hf y)]; exact t1')).1
    rw [cd_eq (hf y) (hf v0) O.slt t1', t3, vl_odd] at a
    have b : PT4.Gf.fv E (val y) (p : ℤ) = y.1 n := PT4.Gf.fv_h E (val y) (.inl n)
    rw [b] at a
    rw [a]; push_cast; ring) v0
  let fV : Fintype (VV (PT4.Gf.Qc' (PT4.Gf.In A) (PT4.Gf.Kn A) (Fin A.sq.length) ⊕ Fin A.sq.length) (PT4.Gf.lay E N).N1 (PT4.Gf.lay E N).M1 (PT4.Gf.lay E N).S.card) := Fintype.ofFinite _
  refine ⟨_, fV, _, Θ, ?_, poly_c (inp.sys v0) _, h1⟩
  have k := Fintype.card_le_of_injective (Sum.inl : ZMod ((PT4.Gf.lay E N).N1 + (PT4.Gf.lay E N).S.card + 100 + 1) → VV (PT4.Gf.Qc' (PT4.Gf.In A) (PT4.Gf.Kn A) (Fin A.sq.length) ⊕ Fin A.sq.length) (PT4.Gf.lay E N).N1 (PT4.Gf.lay E N).M1 (PT4.Gf.lay E N).S.card) Sum.inl_injective
  rw [ZMod.card] at k
  have : N ≤ (PT4.Gf.lay E N).N1 := by show N ≤ N + _ + 100; omega
  exact lt_of_lt_of_le (by omega) k

/-- THEOREM (C): EACH NON-EMPTY BASIC SET OVER ℚ IS THE SPACE OF CLASSES OF A 4-POLYTOPE. S is given by finitely many polynomial equations and strict inequalities over ℚ in finitely many variables. For each N there are a 4-polytope v with
more than N vertices and a homeomorphism of its space of classes with names M(v) onto S, regular over ℚ in both directions; a class has a realization over a subfield L of ℝ exactly if its point has its coordinates in L. -/
theorem basic_is_space {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : G.Basic S) (hne : S.Nonempty) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (Θ : Cls v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧ Biregular Θ.toEquiv ∧ ∀ c L, G.Over c L ↔ ∀ n, (Θ c).1 n ∈ L := by
  have := Fintype.ofFinite ν
  obtain ⟨E, H, rfl⟩ := hS
  obtain ⟨A, hA, Φ, Po, e, o, b, a, c, h1, h2, h3, -, -⟩ := PT4.Ari.basic_sys E H ∅ (fun i hi => absurd hi (Finset.notMem_empty i))
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨V, fV, v, Θ, k1, k2, g1, W, g2, g3⟩ := sys_space hA (Φ ⟨y0, hy0⟩) N
  have bi : Biregular (Θ.trans Φ.symm.toEquiv) := by
    refine ⟨fun n => ?_, fun y => W (Φ y), fun y => ?_, fun x i => ?_⟩
    · have hP := alg_reg (coord (v := v))
      have e1 : (fun w : Real v => ((Θ.trans Φ.symm.toEquiv) (cl w)).1 n) = fun w => ((Θ (cl w)).1 (a n) - (Θ (cl w)).1 o) / ((Θ (cl w)).1 b - (Θ (cl w)).1 o) :=
        funext fun w => h3 (Θ (cl w)) n (Finset.notMem_empty n)
      rw [e1]
      exact hP.div (hP.sub (g1 _) (g1 _)) (hP.sub (g1 _) (g1 _)) fun w => (sub_pos.2 (h2 _)).ne'
    · rw [g2]; rfl
    · have hP := alg_reg (Subtype.val : _ → ν → ℝ) (Y := PT4.Ari.Basic E H)
      refine hP.reg (co := fun y => (Φ y).1) (fun j => ?_) (Reg.comp (g3 x i) Φ)
      have e2 : (fun y => (Φ y).1 j) = fun y => PT4.Ari.ev y.1 (Po j) / PT4.Ari.Nr ∅ y.1 ^ e j := funext fun y => h1 y j
      rw [e2]
      have n0 : ∀ y : PT4.Ari.Basic E H, PT4.Ari.Nr ∅ y.1 ^ e j ≠ 0 := fun y => pow_ne_zero _ (PT4.Ari.Nr_pos ∅ y.1).ne'
      refine hP.div (hP.poly (fun n => reg_coord _ n) (Po j)) (hP.pow ?_ _) n0
      unfold PT4.Ari.Nr
      exact hP.add hP.one (hP.sum _ fun i _ => hP.pow (reg_coord _ i) 2)
  have ho := bi.homeo
  exact ⟨V, fV, v, ⟨Θ.trans Φ.symm.toEquiv, ho.1, ho.2⟩, k1, k2, bi, bi.fields⟩

end PT4.Topo

end

