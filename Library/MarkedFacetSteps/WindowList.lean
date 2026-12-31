/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowStart
public import Library.MarkedFacetSteps.SteepCaps
public import Library.MarkedFacetSteps.ConstantPattern

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_points. As in the paper: ψ(1) >= 0, because 1 is a positive combination of the sides (here: the first, the last two and the closing side give it, `poly_form`). If ψ(1) = 0, then ψ is 0 at 1, x, X, z, Z and at all s_j, so ψ = 0. If λ = ψ(1) > 0, then ψ/λ is the evaluation at the point q with the coordinates ψ(x)/λ and so on.

st_onecut. By `st_points` a vertex form ψ of the list is a positive multiple of a point evaluation, so ψ(1) > 0. for i ≠ k put a = -∂_i h_i, b = ∂_i h_k, b' = ∂_k h_i, a' = -∂_k h_k. At the start values a = γ/t_i, a' = γ/t_k and b, b' > 0 do not depend on γ to first order, so aa' < bb' for small γ, and this is an open condition. If g_i and g_k are both 0 at q, then u = h_i + (a/b) h_k is < 0 at q; but ∂_i u = 0, ∂_k u > 0 and ∂_l u > 0 for the other l, so u is a non-negative combination of the w_ν, and u(q) >= 0. Contradiction.

Definitions. `sdc`: The coefficients at 1, x, X. If a is not the last column, it is X - (a+m)x + am with the next column m; for the last column it is the side back to the first column m, (a+m)x - X - am. `Nx`: b is the next column after a. `sv3`: The value of a function with the coefficients u at the point (x,X), and at a form with the values p at 1, x, X. `sA`: a function of (x,X) and a function of (z,Z) with given coefficients, as elements of F_r. `sJ`: The function s_j. `LD`: The fixed data of the local list:. `Gr`: The numbers i with |i| <= n_* H_0. `Cn`: The names of the local columns: the numbers i, and the rim columns: pin, steep cap, rim cell (none = the smaller zero in the place 1). `LD.par`: The parameter (c_i, Δ_i) of the steep cap i of the pin j, if the pin has the height Z. `LD.rn`: The rim numbers: ξ_{i,k}, and ξ_{i,-} = 2 c_i - ξ_{i,1}. `LD.col`: The local columns, for the heights Z of the pins. `LD.row`: The local rows. `Kn`: The names of the sides of A_K, the sides of B_1, the s_j (false) and 1 - s_j (true), and the steep caps. `LD.core`: The sides, the s_j, 1 - s_j and the steep caps, for the heights Z of the pins. `LD.ht`: The height of the pin j:. `LD.lst`: The list of the sides of A_K and B_1, all s_j, 1 - s_j, all elements of b and all steep caps. `xL`: THE LOCAL LIST x(λ,G) of the paper: the parameter la = (m^i, s_i°)_i, the functions G_i; F gives the vertices f_ν of the polytope Φ as a function of the vectors m^i.

=== STATEMENTS
* poly_form : a form that is non-negative at all sides: p = its value at 1 is >= 0, and it is 0 only for the form 0; for p = 1 the point is between two consecutive columns and above the parabola
* three : Three columns among the numbers i/n_*
* st_points : a form ψ ≠ 0 that is non-negative at all sides of A_K and B_1 and at all s_j, 1 - s_j is λ ev_q with λ > 0 and q in A_K x B_1 x [0,1]^r. Note: "q in the polygon" is given by the values of the sides (they are ψ/λ at the sides, so >= 0) and in the form that is used later: X >= x^2, and x is between two consecutive columns.
* onecut_all : st:onecut for all forms ψ ≠ 0 that are non-negative on the list, not only for the vertex forms (this form is used in the step st:thin); the hand proof is that of `st_onecut`
* st_onecut : At and near the start values each vertex form of x(λ,G) is 0 at most at one g_i. Note: La is the parameter of the star at the start (s_i° > -K_0 is enough); F(m) are the vertices of Φ (`StarPoly`, for all m near the start). "For suitable γ" is: for all small γ > 0. "Near the start values" is a neighbourhood of (la, G_0) in the space of all (λ,G) with G_i in F^0. All other data of the list (mesh, pins, steep caps, K) are arbitrary, so the statement is stronger than the printed one. Vertex form is `IsVF`: ψ ≠ 0, non-negative on the list, zeros of rank d.
-/

/-! # Marked facet steps: window list

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

section sides

variable {κ : Type}

/-- the coefficients at 1, x, X. If a is not the last column, it is X - (a+m)x + am with the next column m; for the last column it is the side back to the first column m, (a+m)x - X - am. -/
noncomputable def sdc (c : κ → ℝ) (a : κ) : Fin 3 → ℝ := by
  classical exact if ∃ b, c a < c b then ![c a * sInf (c '' {b | c a < c b}), -(c a + sInf (c '' {b | c a < c b})), 1]
    else ![-(c a * sInf (Set.range c)), c a + sInf (Set.range c), -1]

/-- b is the next column after a -/
def Nx (c : κ → ℝ) (a b : κ) : Prop := c a < c b ∧ ∀ e, c a < c e → c b ≤ c e

theorem sdc_nx {c : κ → ℝ} {a b : κ} (h : Nx c a b) : sdc c a = ![c a * c b, -(c a + c b), 1] := by
  have e : sInf (c '' {b | c a < c b}) = c b := IsLeast.csInf_eq ⟨⟨b, h.1, rfl⟩, by rintro _ ⟨e, he, rfl⟩; exact h.2 e he⟩
  unfold sdc; rw [if_pos ⟨b, h.1⟩, e]

theorem sdc_last {c : κ → ℝ} {a m : κ} (h : ∀ b, c b ≤ c a) (hm : ∀ b, c m ≤ c b) : sdc c a = ![-(c a * c m), c a + c m, -1] := by
  have e : sInf (Set.range c) = c m := IsLeast.csInf_eq ⟨⟨m, rfl⟩, by rintro _ ⟨e, rfl⟩; exact hm e⟩
  unfold sdc; rw [if_neg (by push Not; exact h), e]

theorem nx_ex [Finite κ] (c : κ → ℝ) {a b : κ} (h : c a < c b) : ∃ m, Nx c a m := by
  obtain ⟨m, h1, h2⟩ := Set.exists_min_image {b | c a < c b} c (Set.toFinite _) ⟨b, h⟩
  exact ⟨m, h1, fun e he => h2 e he⟩

/-- the value of a function with the coefficients u at the point (x,X), and at a form with the values p at 1, x, X -/
def sv3 (u : Fin 3 → ℝ) (p : ℝ) (x X : ℝ) : ℝ := u 0 * p + u 1 * x + u 2 * X

theorem sv_nx {c : κ → ℝ} {a b : κ} (h : Nx c a b) (p x X : ℝ) : sv3 (sdc c a) p x X = c a * c b * p - (c a + c b) * x + X := by
  rw [sdc_nx h]; simp [sv3]; ring

theorem sv_last {c : κ → ℝ} {a m : κ} (h : ∀ b, c b ≤ c a) (hm : ∀ b, c m ≤ c b) (p x X : ℝ) : sv3 (sdc c a) p x X = (c a + c m) * x - X - c a * c m * p := by
  rw [sdc_last h hm]; simp [sv3]; ring

/-- a form that is non-negative at all sides: p = its value at 1 is >= 0, and it is 0 only for the form 0; for p = 1 the point is between two consecutive columns and above the parabola -/
theorem poly_form [Finite κ] {c : κ → ℝ} (h3 : ∃ a b e, c a < c b ∧ c b < c e) {p x X : ℝ} (h : ∀ a, 0 ≤ sv3 (sdc c a) p x X) :
    0 ≤ p ∧ (p = 0 → x = 0 ∧ X = 0) ∧ (p = 1 → x ^ 2 ≤ X ∧ ∃ a b, Nx c a b ∧ c a ≤ x ∧ x ≤ c b) := by
  obtain ⟨a, b, e, hab, hbe⟩ := h3
  haveI : Nonempty κ := ⟨a⟩
  obtain ⟨lo, hlo⟩ := Finite.exists_min c
  obtain ⟨hi, hhi⟩ := Finite.exists_max c
  have l1 : c lo < c b := (hlo a).trans_lt hab
  have l2 : c b < c hi := hbe.trans_le (hhi e)
  obtain ⟨lo', n1⟩ := nx_ex c l1
  obtain ⟨hi', h1, h2⟩ := Set.exists_max_image {e | c e < c hi} c (Set.toFinite _) ⟨b, l2⟩
  have n2 : Nx c hi' hi := ⟨h1, fun e he => not_lt.1 fun k => absurd (h2 e k) (not_le.2 he)⟩
  have q1 := h lo; rw [sv_nx n1] at q1
  have q2 := h hi'; rw [sv_nx n2] at q2
  have q3 := h hi; rw [sv_last hhi hlo] at q3
  have k1 : c lo' < c hi := (n1.2 b l1).trans_lt l2
  have k2 : c lo < c hi' := l1.trans_le (h2 b l2)
  have a1 : c lo * p ≤ x := by
    have : 0 ≤ (c hi - c lo') * (x - c lo * p) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right this (sub_pos.2 k1)]
  have a2 : x ≤ c hi * p := by
    have : 0 ≤ (c hi' - c lo) * (c hi * p - x) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right this (sub_pos.2 k2)]
  have p0 : 0 ≤ p := by
    have : 0 ≤ (c hi - c lo) * p := by nlinarith
    exact nonneg_of_mul_nonneg_right this (sub_pos.2 (l1.trans l2))
  refine ⟨p0, fun e => ?_, fun e => ?_⟩
  · subst e
    have x0 : x = 0 := by linarith
    subst x0; exact ⟨rfl, by linarith⟩
  · subst e
    rw [mul_one] at a1 a2
    by_cases q : x = c hi
    · refine ⟨?_, hi', hi, n2, by rw [q]; exact h1.le, q.le⟩
      subst q; nlinarith
    · obtain ⟨m, m1, m2⟩ := Set.exists_max_image {e | c e ≤ x} c (Set.toFinite _) ⟨lo, a1⟩
      have m3 : c m < c hi := lt_of_le_of_lt m1 (lt_of_le_of_ne a2 q)
      obtain ⟨m', n⟩ := nx_ex c m3
      have m4 : x ≤ c m' := not_lt.1 fun k => absurd (m2 m' k.le) (not_le.2 n.1)
      have := h m; rw [sv_nx n] at this
      have m1 : c m ≤ x := m1
      exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 m4)], m, m', n, m1, m4⟩

end sides

section list

variable {r : ℕ}

/-- a function of (x,X) and a function of (z,Z) with given coefficients, as elements of F_r -/
def sA (u : Fin 3 → ℝ) : FF r := (![u 0, u 1, u 2, 0, 0], 0)

def sB (u : Fin 3 → ℝ) : FF r := (![u 0, 0, 0, u 1, u 2], 0)

/-- the function s_j -/
noncomputable def sJ (j : Fin r) : FF r := (0, Pi.single j 1)

theorem ev_sA (u : Fin 3 → ℝ) (x X z Z : ℝ) (s : Fin r → ℝ) : ev x X z Z s (sA u) = sv3 u 1 x X := by rw [ev_app]; simp [sA, sv3]

theorem ev_sB (u : Fin 3 → ℝ) (x X z Z : ℝ) (s : Fin r → ℝ) : ev x X z Z s (sB u) = sv3 u 1 z Z := by rw [ev_app]; simp [sB, sv3]

theorem ev_sJ (j : Fin r) (x X z Z : ℝ) (s : Fin r → ℝ) : ev x X z Z s (sJ j) = s j := by rw [ev_app]; simp [sJ, Pi.single_apply]

/-- THE FIXED DATA OF THE LOCAL LIST: -/
structure LD (r : ℕ) (B J : Type) where
  ka : ℝ
  δ : ℝ
  K0 : ℝ
  K : ℝ
  R : RP r → ℝ
  n : ℕ
  H0 : ℕ
  q : J → B
  x0 : J → ℝ
  z0 : J → ℝ
  s0 : J → Fin r → ℝ
  ξ : J → Fin (r + 2) → RP r → ℝ

variable {B J : Type}

/-- the numbers i with |i| <= n_* H_0 -/
abbrev Gr (D : LD r B J) := Set.Icc (-((D.n * D.H0 : ℕ) : ℤ)) ((D.n * D.H0 : ℕ) : ℤ)

/-- the names of the local columns: the numbers i, and the rim columns: pin, steep cap, rim cell (none = the smaller zero in the place 1) -/
abbrev Cn (D : LD r B J) := Gr D ⊕ J × Fin (r + 2) × Option (RP r)

/-- the parameter (c_i, Δ_i) of the steep cap i of the pin j, if the pin has the height Z -/
noncomputable def LD.par (D : LD r B J) (j : J) (i : Fin (r + 2)) (Z : ℝ) : SP r := pX D.R (D.z0 j) Z (D.s0 j) (D.ξ j i)

/-- the rim numbers: ξ_{i,k}, and ξ_{i,-} = 2 c_i - ξ_{i,1} -/
noncomputable def LD.rn (D : LD r B J) (j : J) (i : Fin (r + 2)) (Z : ℝ) : Option (RP r) → ℝ
  | some k => D.ξ j i k
  | none => 2 * (D.par j i Z).1 - D.ξ j i (.inl 0)

/-- the local columns, for the heights Z of the pins -/
noncomputable def LD.col (D : LD r B J) (Z : J → ℝ) : Cn D → ℝ
  | .inl i => (i : ℤ) / D.n
  | .inr (j, i, k) => D.x0 j + D.rn j i (Z j) k / D.K

/-- the local rows -/
noncomputable def LD.row (D : LD r B J) (i : Gr D) : ℝ := (i : ℤ) / D.n

/-- the names of the sides of A_K, the sides of B_1, the s_j (false) and 1 - s_j (true), and the steep caps -/
abbrev Kn (D : LD r B J) := Cn D ⊕ Gr D ⊕ Fin r × Bool ⊕ J × Fin (r + 2)

/-- the sides, the s_j, 1 - s_j and the steep caps, for the heights Z of the pins -/
noncomputable def LD.core (D : LD r B J) (Z : J → ℝ) : Kn D → FF r
  | .inl a => sA (sdc (D.col Z) a)
  | .inr (.inl a) => sB (sdc D.row a)
  | .inr (.inr (.inl (j, false))) => sJ j
  | .inr (.inr (.inl (j, true))) => one1 - sJ j
  | .inr (.inr (.inr (j, i))) => Yc D.K (D.x0 j) (D.z0 j) (Z j) (D.s0 j) (D.par j i (Z j))

/-- the height of the pin j: -/
noncomputable def LD.ht (D : LD r B J) (b : B → FF r) (j : J) : ℝ := LL (b (D.q j)) (D.x0 j) (D.z0 j) (D.s0 j)

/-- the list of the sides of A_K and B_1, all s_j, 1 - s_j, all elements of b and all steep caps -/
noncomputable def LD.lst (D : LD r B J) (b : B → FF r) : Kn D ⊕ B → FF r := Sum.elim (D.core (D.ht b)) b

theorem form_exp (ψ : FF r →ₗ[ℝ] ℝ) (w : FF r) : ψ w = w.1 0 * ψ one1 + w.1 1 * ψ (sA ![0, 1, 0]) + w.1 2 * ψ (sA ![0, 0, 1]) + w.1 3 * ψ (sB ![0, 1, 0]) + w.1 4 * ψ (sB ![0, 0, 1]) + ∑ j, w.2 j * ψ (sJ j) := by
  have e : w = w.1 0 • one1 + w.1 1 • sA ![0, 1, 0] + w.1 2 • sA ![0, 0, 1] + w.1 3 • sB ![0, 1, 0] + w.1 4 • sB ![0, 0, 1] + ∑ j, w.2 j • sJ j := by
    refine Prod.ext ?_ ?_
    · funext k
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sJ, one1, sA, sB]
      fin_cases k <;> simp
    · funext l
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sJ, one1, sA, sB]
      simp [Pi.single_apply]
  conv_lhs => rw [e]
  simp only [map_add, map_smul, map_sum, smul_eq_mul]

theorem form_sA (ψ : FF r →ₗ[ℝ] ℝ) (u : Fin 3 → ℝ) : ψ (sA u) = sv3 u (ψ one1) (ψ (sA ![0, 1, 0])) (ψ (sA ![0, 0, 1])) := by
  rw [form_exp ψ (sA u)]; simp [sA, sv3]

theorem form_sB (ψ : FF r →ₗ[ℝ] ℝ) (u : Fin 3 → ℝ) : ψ (sB u) = sv3 u (ψ one1) (ψ (sB ![0, 1, 0])) (ψ (sB ![0, 0, 1])) := by
  rw [form_exp ψ (sB u)]; simp [sB, sv3]

/-- three columns among the numbers i/n_* -/
theorem three {D : LD r B J} (hn : 1 ≤ D.n) (hH : 1 ≤ D.H0) (Z : J → ℝ) : (∃ a b e, D.col Z a < D.col Z b ∧ D.col Z b < D.col Z e) ∧ ∃ a b e, D.row a < D.row b ∧ D.row b < D.row e := by
  have h1 : (1 : ℤ) ≤ ((D.n * D.H0 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul hn hH
  have n0 : (0 : ℝ) < D.n := by exact_mod_cast hn
  let g (i : ℤ) (h : |i| ≤ 1) : Gr D := ⟨i, by have := abs_le.1 h; exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩
  have v : ∀ i h, D.row (g i h) = i / D.n := fun i h => rfl
  have a0 : |(0 : ℤ)| ≤ 1 := by decide
  have a1 : |(1 : ℤ)| ≤ 1 := by decide
  have a2 : |(-1 : ℤ)| ≤ 1 := by decide
  have k1 : D.row (g (-1) a2) < D.row (g 0 a0) := by rw [v _ a2, v _ a0]; refine div_lt_div_of_pos_right ?_ n0; norm_num
  have k2 : D.row (g 0 a0) < D.row (g 1 a1) := by rw [v _ a0, v _ a1]; refine div_lt_div_of_pos_right ?_ n0; norm_num
  exact ⟨⟨.inl _, .inl _, .inl _, k1, k2⟩, _, _, _, k1, k2⟩

/-- a form ψ ≠ 0 that is non-negative at all sides of A_K and B_1 and at all s_j, 1 - s_j is λ ev_q with λ > 0 and q in A_K x B_1 x [0,1]^r.
HAND PROOF. As in the paper: ψ(1) >= 0, because 1 is a positive combination of the sides (here: the first, the last two and the closing side give it, `poly_form`). If ψ(1) = 0, then ψ is 0 at 1, x, X, z, Z and at all s_j, so ψ = 0. If λ = ψ(1) > 0, then ψ/λ is the evaluation at the point q with the coordinates ψ(x)/λ and so on.
FIDELITY. "q in the polygon" is given by the values of the sides (they are ψ/λ at the sides, so >= 0) and in the form that is used later: X >= x^2, and x is between two consecutive columns. -/
theorem st_points (D : LD r B J) [Finite J] (hn : 1 ≤ D.n) (hH : 1 ≤ D.H0) (Z : J → ℝ) {ψ : FF r →ₗ[ℝ] ℝ} (h0 : ψ ≠ 0) (h : ∀ k, 0 ≤ ψ (D.core Z k)) :
    ∃ (l x X z Z' : ℝ) (s : Fin r → ℝ), 0 < l ∧ ψ = l • ev x X z Z' s ∧ x ^ 2 ≤ X ∧ z ^ 2 ≤ Z' ∧ (∀ j, 0 ≤ s j ∧ s j ≤ 1) ∧ ∃ a b, Nx (D.col Z) a b ∧ D.col Z a ≤ x ∧ x ≤ D.col Z b := by
  obtain ⟨t1, t2⟩ := three hn hH Z
  have hA : ∀ a, 0 ≤ sv3 (sdc (D.col Z) a) (ψ one1) (ψ (sA ![0, 1, 0])) (ψ (sA ![0, 0, 1])) := fun a => by rw [← form_sA]; exact h (.inl a)
  have hB : ∀ a, 0 ≤ sv3 (sdc D.row a) (ψ one1) (ψ (sB ![0, 1, 0])) (ψ (sB ![0, 0, 1])) := fun a => by rw [← form_sB]; exact h (.inr (.inl a))
  have s1 : ∀ j, 0 ≤ ψ (sJ j) := fun j => h (.inr (.inr (.inl (j, false))))
  have s2 : ∀ j, ψ (sJ j) ≤ ψ one1 := fun j => by have := h (.inr (.inr (.inl (j, true)))); have : 0 ≤ ψ (one1 - sJ j) := this; rw [map_sub] at this; linarith
  obtain ⟨p0, p1, -⟩ := poly_form t1 hA
  have q1 := (poly_form t2 hB).2.1
  have pp : 0 < ψ one1 := lt_of_le_of_ne p0 fun e => h0 (by
    obtain ⟨e1, e2⟩ := p1 e.symm
    obtain ⟨e3, e4⟩ := q1 e.symm
    have e5 : ∀ j, ψ (sJ j) = 0 := fun j => le_antisymm (by rw [e]; exact s2 j) (s1 j)
    refine LinearMap.ext fun w => ?_; rw [form_exp ψ w, ← e, e1, e2, e3, e4]; simp [e5])
  set l := ψ one1 with hl
  have dv : ∀ (u : Fin 3 → ℝ) (x X : ℝ), sv3 u 1 (x / l) (X / l) = sv3 u l x X / l := fun u x X => by unfold sv3; field_simp
  obtain ⟨-, -, a3⟩ := poly_form (p := 1) t1 fun a => by rw [dv]; exact div_nonneg (hA a) pp.le
  obtain ⟨-, -, b3⟩ := poly_form (p := 1) t2 fun a => by rw [dv]; exact div_nonneg (hB a) pp.le
  refine ⟨l, _, _, _, _, fun j => ψ (sJ j) / l, pp, ?_, (a3 rfl).1, (b3 rfl).1, fun j => ⟨div_nonneg (s1 j) pp.le, (div_le_one pp).2 (s2 j)⟩, (a3 rfl).2⟩
  refine LinearMap.ext fun w => ?_
  rw [form_exp ψ w, LinearMap.smul_apply, ev_app, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · field_simp; ring
  · refine Finset.sum_congr rfl fun j _ => ?_; field_simp

end list

section onecut

variable {r : ℕ} {I V J : Type} [Fintype V]

/-- THE LOCAL LIST x(λ,G) of the paper: the parameter la = (m^i, s_i°)_i, the functions G_i; F gives the vertices f_ν of the polytope Φ as a function of the vectors m^i -/
noncomputable def xL (D : LD r (V ⊕ I) J) (F : (I → FV r) → V → FV r) (la : I → FV r × ℝ) (G : I → FF r) : Kn D ⊕ (V ⊕ I) → FF r :=
  D.lst (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G)

/-- st:onecut for all forms ψ ≠ 0 that are non-negative on the list, not only for the vertex forms (this form is used in the step st:thin); the hand proof is that of `st_onecut` -/
theorem onecut_all [Finite I] [Finite J] (D : LD r (V ⊕ I) J) (hn : 1 ≤ D.n) (hH : 1 ≤ D.H0) (hk : D.ka ≠ 0) (hd : D.δ ≠ 0) {inc : V → I → Prop} {F : (I → FV r) → V → FV r} {la : I → FV r × ℝ}
    (hF : ∀ᶠ m in 𝓝 (fun i => (la i).1), StarPoly m (F m) inc) (hs : ∀ i, 0 < D.K0 + (la i).2) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la, G0 D.ka D.δ D.K0 γ inc (F fun i => (la i).1) la), (∀ i, evq (x.2 i) = 0) →
      ∀ ψ : FF r →ₗ[ℝ] ℝ, ψ ≠ 0 → (∀ u, 0 ≤ ψ (xL D F x.1 x.2 u)) → ∀ i k, ψ (xL D F x.1 x.2 (.inr (.inr i))) = 0 → ψ (xL D F x.1 x.2 (.inr (.inr k))) = 0 → i = k := by
  filter_upwards [onecut_near (F := F) hk hd hF hs] with γ h
  filter_upwards [h] with x hx hG ψ h0 hψ i k hi hk'
  obtain ⟨l, _, _, _, _, _, l0, e, -⟩ := st_points D hn hH _ h0 fun k => hψ (.inl k)
  exact hx hG ψ (by rw [e, LinearMap.smul_apply, ev_one]; simpa using l0) (fun ν => hψ (.inr (.inl ν))) i k hi hk'

/-- at and near the start values each vertex form of x(λ,G) is 0 at most at one g_i.
HAND PROOF. By `st_points` a vertex form ψ of the list is a positive multiple of a point evaluation, so ψ(1) > 0. for i ≠ k put a = -∂_i h_i, b = ∂_i h_k, b' = ∂_k h_i, a' = -∂_k h_k. At the start values a = γ/t_i, a' = γ/t_k and b, b' > 0 do not depend on γ to first order, so aa' < bb' for small γ, and this is an open condition. If g_i and g_k are both 0 at q, then u = h_i + (a/b) h_k is < 0 at q; but ∂_i u = 0, ∂_k u > 0 and ∂_l u > 0 for the other l, so u is a non-negative combination of the w_ν, and u(q) >= 0. Contradiction.
FIDELITY. la is the parameter of the star at the start (s_i° > -K_0 is enough); F(m) are the vertices of Φ (`StarPoly`, for all m near the start). "For suitable γ" is: for all small γ > 0. "Near the start values" is a neighbourhood of (la, G_0) in the space of all (λ,G) with G_i in F^0. All other data of the list (mesh, pins, steep caps, K) are arbitrary, so the statement is stronger than the printed one. Vertex form is `IsVF`: ψ ≠ 0, non-negative on the list, zeros of rank d. -/
theorem st_onecut [Finite I] [Finite J] (D : LD r (V ⊕ I) J) (hn : 1 ≤ D.n) (hH : 1 ≤ D.H0) (hk : D.ka ≠ 0) (hd : D.δ ≠ 0) {inc : V → I → Prop} {F : (I → FV r) → V → FV r} {la : I → FV r × ℝ}
    (hF : ∀ᶠ m in 𝓝 (fun i => (la i).1), StarPoly m (F m) inc) (hs : ∀ i, 0 < D.K0 + (la i).2) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la, G0 D.ka D.δ D.K0 γ inc (F fun i => (la i).1) la), (∀ i, evq (x.2 i) = 0) →
      ∀ ψ : FF r →ₗ[ℝ] ℝ, IsVF (xL D F x.1 x.2) ψ → ∀ i k, ψ (xL D F x.1 x.2 (.inr (.inr i))) = 0 → ψ (xL D F x.1 x.2 (.inr (.inr k))) = 0 → i = k := by
  filter_upwards [onecut_all D hn hH hk hd hF hs] with γ h
  filter_upwards [h] with x hx hG ψ hψ using hx hG ψ hψ.1 hψ.2.1

end onecut

end PaperM
