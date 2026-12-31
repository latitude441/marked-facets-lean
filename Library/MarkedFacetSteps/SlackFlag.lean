/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
slack1. If a linear bijection A takes (1, w_a) to c_a (1, w'_a), then M_w is also a matrix of the values, up to positive row factors, of forms of the facets at the points of w'. Two forms of one facet differ by a factor, since the vertices of the facet span a space of codimension one; the factor is positive, because both are positive at a vertex outside the facet. This gives the scaling. Conversely, if M_{w'} arises by the scaling, then M_w is up to row factors a matrix of values of forms at w and also at w'. The columns z of a chart of the whole polytope give a linear bijection from the row space of M_w to R x R^d; it takes the row a to a positive multiple of (1, W_a) for one realization W. The map x -> (values of the forms at x) is injective on R x R^d, with the row space as its image. So w and w' are both equivalent to W.

flag_step. For i < k the name a_i is in tau_i, so in tau_{k-1}, so in g_k; hence m(a_i, g_k) = 0. And m(a_k, g_k) > 0, since a_k is not in g_k. So the d + 1 rows a_i of m are independent, and since the rank of m is at most d + 1, it is d + 1 and these rows span the row space. For a facet h let lam be the solution of sum_k m(a_i, g_k) lam_k = m(a_i, h) for i = 0, ..., d (Cramer's rule). The linear form "column h minus sum lam_k column g_k" on the row space is 0 at the rows a_i, so it is 0 at all rows. By Cramer's rule lam_k is a polynomial in the entries of m, divided by the determinant of (m(a_i, g_k)), which has no zero on S.

slack2. Let R be the space spanned by the rows of m; its dimension is d + 1. The coordinate form at the column of a facet g is 0 at the rows of the names in g and positive at the other rows. By `Along.li` the d + 1 columns g_0, ..., g_d are coordinates on R. So the vectors x_a are the vertices of this cone in the coordinates g_k. The slice where the sum of all columns is 1 is a realization w of P, and x_a is a positive multiple of the vector (1, w_a) in suitable linear coordinates. The columns of m are forms of the facets at the rows, so by the uniqueness of facet forms up to a positive factor m(a, g) = r_a s_g M_w(a, g). So m is the matrix with the entry 1 on T in the class of M_w; there is only one, since T is a spanning forest.

Definitions. `dl`: delta_c(x) = det(w_{b_1} - w_a, ..., w_{b_{D-1}} - w_a, x - w_a) for the list c = (a; b_1, ..., b_{D-1}), D = n + 1. The vectors are the rows here; the determinant is the same. `ng`: n_g(x) = sum over all lists c = (a; b_1, ..., b_{D-1}) of names in g of delta_c(x) delta_c(w_k), with a fixed name k = k_g not in g. Equation (eq:ng) of the paper. `Mw`: THE MATRIX OF THE PAPER: M_w(a, g) = n_g(w_a), for a choice k of a name k_g outside g for each facet g. `CFlag`: a complete flag of faces: d + 2 faces t 0 = {} < t 1 < ... < t (d + 1) = V. The paper writes tau_i for t (i + 1). `Along`: The choice of the paper: a_i in tau_i but not in tau_{i-1}, and a facet g_i that contains tau_{i-1} but not a_i. `lam`: The coefficients: Cramer's rule in the rows a_0, ..., a_d.

=== STATEMENTS
* dl_form : delta_c is affine in x: it is a linear form on R x R^D at (1, x)
* dl_zero : If a non-zero vector is orthogonal to all rows, the determinant is 0
* form_split : a linear form on R x R^D as a number and a vector
* ng_form : STEP st:ng (facet forms): n_g is affine in x, 0 at the vertices of the facet g and positive at all other vertices. Let h be a form of the facet g. Each delta_c is affine and 0 at the vertices of g, because the rows are then orthogonal to the linear part of h. The vertices of g span a space of dimension D in R x R^D, so delta_c = t_c h with a number t_c. So n_g = (sum t_c^2) h(w_k) h. Here h(w_k) > 0, and one t_c is not 0: take D independent vertices j_1, ..., j_D of g; with w_k they are a basis of R x R^D, so delta_c(w_k) is not 0 for the list c = (j_1; j_2, ..., j_D). Note: The paper says in addition that n_g is non-negative on the whole polytope and 0 on it only on g; this follows, since n_g is affine.
* Mw_slack : M_w has the pattern (0 for a in g, positive for a not in g) and is a slack matrix of w
* slack_scale : For ALL choices of the forms of the facets: M a slack matrix of w, M' of w', both with the pattern
* slack1 : STEP st:slack1. Note: The degree of the polytope is n + 1, that is d >= 1 as in the paper. `v` is P, `Mw w k` is the matrix M_w(a, g) = n_g(w_a) with the forms (eq:ng), `k g` is the fixed name k_g outside g (the same for w and w'). "Equivalent" is `IsProjIso _ _ (Equiv.refl V)`. No difference to the paper. `slack_scale` is the same for each choice of the facet forms and for each d.
* flag_step : STEP st:flag. "Let {} = tau_{-1} < tau_0 < ... < tau_d = V be a complete flag of faces of P. For i = 0, ..., d choose a_i in tau_i minus tau_{i-1} and a facet g_i containing tau_{i-1} with a_i not in g_i. Note: `NF v T` is the set S of the paper for the forest T; T may be any graph here. The indices of the flag are moved by one. Regular on S: `Reg` in the coordinates of the matrix, one quotient of polynomials over Q without a zero of the denominator on S. The third part of the statement gives the coefficients as functions `lam h k` on S, for each facet h. That the choices a, g exist is `along_exists`. No difference to the paper.
* slack2_gen : STEP st:slack2, for all choices of the facet forms and for each d.
* slack2 : STEP st:slack2. "Let m in S. Note: `B` is the linear bijection between R x R^d and R^{d+1} that takes the vector (1, w_a) to c_a x_a, c_a > 0. "With the normalized matrix m" is: m is in the class of M_w up to positive scaling of the rows and columns, and each m' in S in this class is m. The degree is n + 1, that is d >= 1 as in the paper; `slack2_gen` is the same for each d >= 0 and each choice of forms.
-/

/-! # Marked facet steps: slack flag

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module MvPolynomial

namespace PL.M5

open PT4.GConv

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G (Reg coord)

open PT4Fin (Eh hom)

section forms

variable {V : Type} {n : ℕ}

/-- delta_c(x) = det(w_{b_1} - w_a, ..., w_{b_{D-1}} - w_a, x - w_a) for the list c = (a; b_1, ..., b_{D-1}), D = n + 1. The vectors are the rows here; the determinant is the same. -/
noncomputable def dl (w : V → Fin (n + 1) → ℝ) (a : V) (b : Fin n → V) (x : Fin (n + 1) → ℝ) : ℝ :=
  (Matrix.of (Fin.snoc (fun i => w (b i) - w a) (x - w a) : Fin (n + 1) → Fin (n + 1) → ℝ)).det

open Classical in
/-- n_g(x) = sum over all lists c = (a; b_1, ..., b_{D-1}) of names in g of delta_c(x) delta_c(w_k), with a fixed name k = k_g not in g. Equation (eq:ng) of the paper. -/
noncomputable def ng [Fintype V] (w : V → Fin (n + 1) → ℝ) (g : Set V) (k : V) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ c : V × (Fin n → V), if c.1 ∈ g ∧ ∀ i, c.2 i ∈ g then dl w c.1 c.2 x * dl w c.1 c.2 (w k) else 0

/-- delta_c is affine in x: it is a linear form on R x R^D at (1, x) -/
theorem dl_form (w : V → Fin (n + 1) → ℝ) (a : V) (b : Fin n → V) : ∃ A : Dual ℝ (Eh (n + 1)), ∀ x, A (1, x) = dl w a b x := by
  refine ⟨((Matrix.detRowAlternating (R := ℝ) (n := Fin (n + 1))).toMultilinearMap.toLinearMap (Fin.snoc (fun i => w (b i) - w a) 0 : Fin (n + 1) → Fin (n + 1) → ℝ) (Fin.last n)).comp
    (LinearMap.snd ℝ ℝ (Fin (n + 1) → ℝ) - (LinearMap.fst ℝ ℝ (Fin (n + 1) → ℝ)).smulRight (w a)), fun x => ?_⟩
  show Matrix.det (Function.update (Fin.snoc (fun i => w (b i) - w a) 0 : Fin (n + 1) → Fin (n + 1) → ℝ) (Fin.last n) (x - (1 : ℝ) • w a)) = Matrix.det _
  rw [one_smul, Fin.update_snoc_last]; rfl

/-- if a non-zero vector is orthogonal to all rows, the determinant is 0 -/
theorem dl_zero {w : V → Fin (n + 1) → ℝ} {a : V} {b : Fin n → V} {x : Fin (n + 1) → ℝ} {η : Fin (n + 1) → ℝ} (h0 : η ≠ 0) (h1 : ∀ i, (w (b i) - w a) ⬝ᵥ η = 0) (h2 : (x - w a) ⬝ᵥ η = 0) : dl w a b x = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨η, h0, funext fun r => ?_⟩
  show (Fin.snoc (fun i => w (b i) - w a) (x - w a) : Fin (n + 1) → Fin (n + 1) → ℝ) r ⬝ᵥ η = 0
  refine Fin.lastCases ?_ (fun r => ?_) r
  · rw [Fin.snoc_last]; exact h2
  · rw [Fin.snoc_castSucc]; exact h1 r

/-- a linear form on R x R^D as a number and a vector -/
theorem form_split (f : Dual ℝ (Eh (n + 1))) : ∃ η : Fin (n + 1) → ℝ, ∀ t x, f (t, x) = t * f (1, 0) + x ⬝ᵥ η := by
  refine ⟨fun i => f (0, Pi.single i 1), fun t x => ?_⟩
  have e : ((t, x) : Eh (n + 1)) = t • (1, 0) + ∑ i, x i • ((0 : ℝ), (Pi.single i 1 : Fin (n + 1) → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_add, Prod.snd_sum]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]; rfl

/-- STEP st:ng (facet forms): n_g is affine in x, 0 at the vertices of the facet g and positive at all other vertices.
HAND PROOF (the proof of the paper). Let h be a form of the facet g. Each delta_c is affine and 0 at the vertices of g, because the rows are then orthogonal to the linear part of h. The vertices of g
span a space of dimension D in R x R^D, so delta_c = t_c h with a number t_c. So n_g = (sum t_c^2) h(w_k) h. Here h(w_k) > 0, and one t_c is not 0: take D independent vertices j_1, ..., j_D of g; with w_k they are a
basis of R x R^D, so delta_c(w_k) is not 0 for the list c = (j_1; j_2, ..., j_D).
FIDELITY. The paper says in addition that n_g is non-negative on the whole polytope and 0 on it only on g; this follows, since n_g is affine. -/
theorem ng_form [Fintype V] {w : V → Fin (n + 1) → ℝ} (hw : IsPolytope w) (g : Fac w) {k : V} (hk : k ∉ g.1) :
    ∃ A : Dual ℝ (Eh (n + 1)), (∀ x, A (1, x) = ng w g.1 k x) ∧ (∀ i ∈ g.1, ng w g.1 k (w i) = 0) ∧ ∀ i, i ∉ g.1 → 0 < ng w g.1 k (w i) := by
  classical
  obtain ⟨h, h0, h1⟩ := (isFace_vf w g.1).1 g.2.1
  obtain ⟨η, hη⟩ := form_split h
  have a0 : ∀ {i}, i ∈ g.1 → h (1, 0) + w i ⬝ᵥ η = 0 := fun {i} hi => by have := h0 i hi; rw [show hom w i = (1, w i) from rfl, hη, one_mul] at this; exact this
  have η0 : ∀ {i}, i ∈ g.1 → η ≠ 0 := fun {i} hi q => by
    have b := h1 k hk
    rw [show hom w k = (1, w k) from rfl, hη, one_mul, q, dotProduct_zero, add_zero] at b
    have a := a0 hi
    rw [q, dotProduct_zero, add_zero] at a
    exact b.ne' a
  choose A hA using fun c : V × (Fin n → V) => dl_form w c.1 c.2
  have hg0 : h ≠ 0 := fun q => by have := h1 k hk; rw [q] at this; exact lt_irrefl _ this
  have hc : ∀ c : V × (Fin n → V), (c.1 ∈ g.1 ∧ ∀ i, c.2 i ∈ g.1) → ∃ t : ℝ, A c = t • h := fun c ⟨c1, c2⟩ => by
    refine PT4Fin.form_unique (Submodule.span ℝ (hom w '' g.1)) (rk_fac hw g) _ _ hg0 (PT4Fin.zero_on_span _ _ _ h0) (PT4Fin.zero_on_span _ _ _ fun i hi => ?_)
    rw [hA]
    refine dl_zero (η0 c1) (fun j => ?_) ?_
    · rw [sub_dotProduct]; linarith [a0 (c2 j), a0 c1]
    · rw [sub_dotProduct]; linarith [a0 hi, a0 c1]
  let t : V × (Fin n → V) → ℝ := fun c => if hc' : c.1 ∈ g.1 ∧ ∀ i, c.2 i ∈ g.1 then (hc c hc').choose else 0
  have ht : ∀ c, (c.1 ∈ g.1 ∧ ∀ i, c.2 i ∈ g.1) → ∀ x, dl w c.1 c.2 x = t c * h (1, x) := fun c hc' x => by
    have := (hc c hc').choose_spec
    rw [← hA, this]; simp only [t, hc', dite_eq_left, and_self, implies_true]; rfl
  have val : ∀ x, ng w g.1 k x = (∑ c, t c * t c) * h (1, w k) * h (1, x) := fun x => by
    unfold ng
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with q
    · rw [ht c q, ht c q]; ring
    · simp only [t, q, dite_eq_right, not_false_eq_true]; ring
  -- one of the numbers t_c is not 0
  have pos : 0 < ∑ c, t c * t c := by
    have fl : ∀ m, rk (hom w) g.1 = m → ∃ (j : Fin m → V) (z : Fin m → Fac w), (∀ k, j k ∈ g.1) ∧ (∀ k l, l < k → j l ∈ (z k).1) ∧ ∀ k, j k ∉ (z k).1 := by
      rintro _ rfl; exact flag (fac_sep w) (vf_empty w) ((isFace_vf w _).1 g.2.1)
    obtain ⟨j, z, j1, j2, j3⟩ := fl (n + 1) (rk_fac hw g)
    choose f f0 f1 using fun Z : Fac w => (isFace_vf w Z.1).1 Z.2.1
    let zm : Fin (n + 1 + 1) → Fac w := Fin.snoc z g
    let nm : Fin (n + 1 + 1) → V := Fin.snoc j k
    have sp := (tri (PT4Fin.finrank_Eh (n + 1)) (fun r => hom w (nm r)) (fun r => f (zm r)) (fun r l hl => by
      have hl' : l ≠ Fin.last (n + 1) := fun q => by rw [q] at hl; exact absurd (Fin.le_last r) (not_le.2 hl)
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hl'
      revert hl
      refine Fin.lastCases ?_ (fun r => ?_) r
      · intro _; have := f0 g _ (j1 l); simpa [nm, zm] using this
      · intro hl; have := f0 _ _ (j2 r l (by simpa using hl)); simpa [nm, zm] using this) (fun r => by
      refine Fin.lastCases ?_ (fun r => ?_) r
      · have := (f1 g k hk).ne'; simpa [nm, zm] using this
      · have := (f1 _ _ (j3 r)).ne'; simpa [nm, zm] using this)).2.1
    let c : V × (Fin n → V) := (j 0, fun i => j i.succ)
    have cg : c.1 ∈ g.1 ∧ ∀ i, c.2 i ∈ g.1 := ⟨j1 _, fun i => j1 _⟩
    have d0 : dl w c.1 c.2 (w k) ≠ 0 := fun q => by
      obtain ⟨ξ, ξ0, hξ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
      have r1 : ∀ i : Fin n, (w (j i.succ) - w (j 0)) ⬝ᵥ ξ = 0 := fun i => by
        have := congrFun hξ i.castSucc
        change (Fin.snoc (fun i => w (c.2 i) - w c.1) (w k - w c.1) : Fin (n + 1) → Fin (n + 1) → ℝ) i.castSucc ⬝ᵥ ξ = 0 at this
        rwa [Fin.snoc_castSucc] at this
      have r2 : (w k - w (j 0)) ⬝ᵥ ξ = 0 := by
        have := congrFun hξ (Fin.last n)
        change (Fin.snoc (fun i => w (c.2 i) - w c.1) (w k - w c.1) : Fin (n + 1) → Fin (n + 1) → ℝ) (Fin.last n) ⬝ᵥ ξ = 0 at this
        rwa [Fin.snoc_last] at this
      let B : Dual ℝ (Eh (n + 1)) := (dotProductBilin ℝ ℝ ξ).comp (LinearMap.snd ℝ ℝ _) - (w (j 0) ⬝ᵥ ξ) • LinearMap.fst ℝ ℝ _
      have hB : ∀ s x, B (s, x) = x ⬝ᵥ ξ - (w (j 0) ⬝ᵥ ξ) * s := fun s x => by
        show ξ ⬝ᵥ x - (w (j 0) ⬝ᵥ ξ) * s = _; rw [dotProduct_comm]
      have B0 : B = 0 := by
        refine LinearMap.ext_on_range sp fun r => ?_
        show B (1, w (nm r)) = 0
        rw [hB, mul_one, ← sub_dotProduct]
        refine Fin.lastCases ?_ (fun r => ?_) r
        · simpa [nm] using r2
        · refine Fin.cases ?_ (fun r => ?_) r
          · simp [nm]
          · have e : nm r.succ.castSucc = j r.succ := Fin.snoc_castSucc (α := fun _ => V) _ _ _
            show (w (nm r.succ.castSucc) - w (j 0)) ⬝ᵥ ξ = 0
            rw [e]; exact r1 r
      refine ξ0 (dotProduct_self_eq_zero.1 ?_)
      have := hB 0 ξ
      rw [B0, mul_zero, sub_zero] at this
      exact this.symm
    refine Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨c, Finset.mem_univ _, mul_self_pos.2 fun q => d0 ?_⟩
    rw [ht c cg, q, zero_mul]
  refine ⟨((∑ c, t c * t c) * h (1, w k)) • h, fun x => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [val]; rfl
  · rw [val, show h (1, w i) = 0 from h0 i hi, mul_zero]
  · rw [val]; exact mul_pos (mul_pos pos (h1 k hk)) (h1 i hi)

/-- THE MATRIX OF THE PAPER: M_w(a, g) = n_g(w_a), for a choice k of a name k_g outside g for each facet g -/
noncomputable def Mw [Fintype V] {v : V → Fin (n + 1) → ℝ} (w : V → Fin (n + 1) → ℝ) (k : Fac v → V) : V × Fac v → ℝ := fun p => ng w p.2.1 (k p.2) (w p.1)

/-- M_w has the pattern (0 for a in g, positive for a not in g) and is a slack matrix of w -/
theorem Mw_slack [Fintype V] {v : V → Fin (n + 1) → ℝ} (w : PT4.G.Real v) {k : Fac v → V} (hk : ∀ g, k g ∉ g.1) : Pos v (Mw w.1 k) ∧ IsSlack w.1 (Mw (v := v) w.1 k) := by
  choose A a1 a2 a3 using fun g : Fac v => ng_form w.2.1 ⟨g.1, (fac_real w g.1).2 g.2⟩ (hk g)
  exact ⟨⟨fun i Z h => a2 Z i h, fun i Z h => a3 Z i h⟩, fun _ => 1, A, fun _ => one_pos, fun i Z => by rw [one_mul, a1]; rfl⟩

end forms

section steps

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- for ALL choices of the forms of the facets: M a slack matrix of w, M' of w', both with the pattern -/
theorem slack_scale [Finite V] (hv : IsPolytope v) (w w' : PT4.G.Real v) {M M' : V × Fac v → ℝ} (p : Pos v M) (p' : Pos v M') (s : IsSlack w.1 M) (s' : IsSlack w'.1 M') :
    IsProjIso w.1 w'.1 (Equiv.refl V) ↔ ∃ (r : V → ℝ) (t : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < t g) ∧ ∀ a g, M' (a, g) = r a * t g * M (a, g) := by
  constructor
  · intro h
    obtain ⟨k, a, hk, e⟩ := slack_proj s h
    obtain ⟨k', a', hk', e'⟩ := s'
    have hc : ∀ Z, ∃ c : ℝ, 0 < c ∧ a' Z = c • a Z := fun Z => by
      have hZ : PT4Fin.IsFacet w'.1 Z.1 := (fac_real w' Z.1).2 Z.2
      obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
      have q1 := p.pos j Z hj; have q2 := p'.pos j Z hj
      rw [e] at q1; rw [e'] at q2
      obtain ⟨c, hc⟩ := PT4Fin.form_unique (Submodule.span ℝ (hom w'.1 '' Z.1)) (rk_fac w'.2.1 ⟨Z.1, hZ⟩) (a Z) (a' Z) (fun q => by rw [q] at q1; simp at q1)
        (PT4Fin.zero_on_span _ _ _ fun i hi => by have := p.zero i Z hi; rw [e] at this; exact (mul_eq_zero.1 this).resolve_left (hk i).ne')
        (PT4Fin.zero_on_span _ _ _ fun i hi => by have := p'.zero i Z hi; rw [e'] at this; exact (mul_eq_zero.1 this).resolve_left (hk' i).ne')
      refine ⟨c, ?_, hc⟩
      have a1 : 0 < a Z (1, w'.1 j) := (pos_iff_pos_of_mul_pos q1).1 (hk j)
      have a2 : 0 < a' Z (1, w'.1 j) := (pos_iff_pos_of_mul_pos q2).1 (hk' j)
      rw [hc] at a2
      exact (pos_iff_pos_of_mul_pos (show 0 < c * a Z (1, w'.1 j) from a2)).2 a1
    choose c c0 hc using hc
    refine ⟨fun i => k' i / k i, c, fun i => div_pos (hk' i) (hk i), c0, fun i Z => ?_⟩
    rw [e', e, hc]
    show k' i * (c Z * a Z (1, w'.1 i)) = k' i / k i * c Z * (k i * a Z (1, w'.1 i))
    have := (hk i).ne'
    field_simp
  · rintro ⟨r, t, r0, t0, e⟩
    obtain ⟨z, hz⟩ := whole hv
    have hd := slack_rank s
    have s2 : IsSlack w'.1 M := by
      obtain ⟨k, a, hk, h⟩ := s'
      refine ⟨fun i => (r i)⁻¹ * k i, fun Z => (t Z)⁻¹ • a Z, fun i => mul_pos (inv_pos.2 (r0 i)) (hk i), fun i Z => ?_⟩
      have h1 := h i Z
      rw [e] at h1
      have := (r0 i).ne'; have := (t0 Z).ne'
      show M (i, Z) = (r i)⁻¹ * k i * ((t Z)⁻¹ * a Z (1, w'.1 i))
      field_simp
      linarith
    exact PT4.G.proj_trans (proj_of_slack hv hz p hd s) (PT4.G.proj_symm (proj_of_slack hv hz p hd s2))

/-- STEP st:slack1.
HAND PROOF. If a linear bijection A takes (1, w_a) to c_a (1, w'_a), then M_w is also a matrix of the values, up to positive row factors, of forms of the facets at the points of w'. Two forms of one facet differ by a factor, since
the vertices of the facet span a space of codimension one; the factor is positive, because both are positive at a vertex outside the facet. This gives the scaling. Conversely, if M_{w'} arises by the scaling, then M_w is up to
row factors a matrix of values of forms at w and also at w'. The columns z of a chart of the whole polytope give a linear bijection from the row space of M_w to R x R^d; it takes the row a to a positive multiple of
(1, W_a) for one realization W. The map x -> (values of the forms at x) is injective on R x R^d, with the row space as its image. So w and w' are both equivalent to W.
FIDELITY. The degree of the polytope is n + 1, that is d >= 1 as in the paper. `v` is P, `Mw w k` is the matrix M_w(a, g) = n_g(w_a) with the forms (eq:ng), `k g` is the fixed name k_g outside g (the same for w and w').
"Equivalent" is `IsProjIso _ _ (Equiv.refl V)`. No difference to the paper. `slack_scale` is the same for each choice of the facet forms and for each d. -/
theorem slack1 [Fintype V] {n : ℕ} {v : V → Fin (n + 1) → ℝ} (hv : IsPolytope v) {k : Fac v → V} (hk : ∀ g, k g ∉ g.1) (w w' : PT4.G.Real v) :
    IsProjIso w.1 w'.1 (Equiv.refl V) ↔ ∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, Mw (v := v) w'.1 k (a, g) = r a * s g * Mw (v := v) w.1 k (a, g) :=
  slack_scale hv w w' (Mw_slack w hk).1 (Mw_slack w' hk).1 (Mw_slack w hk).2 (Mw_slack w' hk).2

/-! ## 3. Coordinates along a flag -/
/-- a complete flag of faces: d + 2 faces t 0 = {} < t 1 < ... < t (d + 1) = V. The paper writes tau_i for t (i + 1). -/
structure CFlag (v : V → Fin d → ℝ) (t : Fin (d + 2) → Set V) : Prop where
  face : ∀ i, IsFace v (t i)
  mono : StrictMono t
  bot : t 0 = ∅
  top : t (Fin.last (d + 1)) = Set.univ

/-- the choice of the paper: a_i in tau_i but not in tau_{i-1}, and a facet g_i that contains tau_{i-1} but not a_i -/
structure Along (v : V → Fin d → ℝ) (t : Fin (d + 2) → Set V) (a : Fin (d + 1) → V) (g : Fin (d + 1) → Fac v) : Prop where
  mem : ∀ i, a i ∈ t i.succ
  nmem : ∀ i, a i ∉ t i.castSucc
  sub : ∀ i, t i.castSucc ⊆ (g i).1
  out : ∀ i, a i ∉ (g i).1

theorem Along.tri0 {t : Fin (d + 2) → Set V} (F : CFlag v t) {a : Fin (d + 1) → V} {g : Fin (d + 1) → Fac v} (A : Along v t a g) {i k : Fin (d + 1)} (h : i < k) : a i ∈ (g k).1 :=
  A.sub k (F.mono.monotone (show i.succ ≤ k.castSucc from by rw [Fin.le_def]; simpa using h) (A.mem i))

theorem Along.li [Finite V] (hv : IsPolytope v) {t : Fin (d + 2) → Set V} (F : CFlag v t) {a : Fin (d + 1) → V} {g : Fin (d + 1) → Fac v} (A : Along v t a g) {M : V × Fac v → ℝ} (p : Pos v M) (hd : finrank ℝ (R M) ≤ d + 1) :
    LinearIndependent ℝ (fun l => xr M (a l)) ∧ Submodule.span ℝ (Set.range fun l => xr M (a l)) = ⊤ ∧ ∀ y, (∀ k, fr M (g k) y = 0) → y = 0 :=
  tri (pat_dim hv p hd) (fun l => xr M (a l)) (fun k => fr M (g k)) (fun _ _ h => p.zero _ _ (A.tri0 F h)) fun k => (p.pos _ _ (A.out k)).ne'

/-- the coefficients: Cramer's rule in the rows a_0, ..., a_d -/
noncomputable def lam (a : Fin (d + 1) → V) (g : Fin (d + 1) → Fac v) (h : Fac v) (k : Fin (d + 1)) (M : V × Fac v → ℝ) : ℝ :=
  ((Matrix.of fun i k => M (a i, g k))⁻¹.mulVec fun i => M (a i, h)) k

/-- STEP st:flag. "Let {} = tau_{-1} < tau_0 < ... < tau_d = V be a complete flag of faces of P. For i = 0, ..., d choose a_i in tau_i minus tau_{i-1} and a facet g_i containing tau_{i-1} with a_i not in g_i.
HAND PROOF. For i < k the name a_i is in tau_i, so in tau_{k-1}, so in g_k; hence m(a_i, g_k) = 0. And m(a_k, g_k) > 0, since a_k is not in g_k. So the d + 1 rows a_i of m are independent, and since the rank of m is at most d + 1, it is d + 1
and these rows span the row space. For a facet h let lam be the solution of sum_k m(a_i, g_k) lam_k = m(a_i, h) for i = 0, ..., d (Cramer's rule). The linear form "column h minus sum lam_k column g_k" on the row space is 0 at the rows a_i, so
it is 0 at all rows. By Cramer's rule lam_k is a polynomial in the entries of m, divided by the determinant of (m(a_i, g_k)), which has no zero on S.
FIDELITY. `NF v T` is the set S of the paper for the forest T; T may be any graph here. The indices of the flag are moved by one. Regular on S: `Reg` in the coordinates of the matrix, one quotient of polynomials over Q
without a zero of the denominator on S. The third part of the statement gives the coefficients as functions `lam h k` on S, for each facet h. That the choices a, g exist is `along_exists`. No difference to the paper. -/
theorem flag_step [Finite V] (hv : IsPolytope v) (T : SimpleGraph (V ⊕ Fac v)) {t : Fin (d + 2) → Set V} (F : CFlag v t) {a : Fin (d + 1) → V} {g : Fin (d + 1) → Fac v} (A : Along v t a g) :
    (∀ m ∈ NF v T, (∀ i k, i < k → m (a i, g k) = 0) ∧ (∀ i, m (a i, g i) ≠ 0) ∧ (Matrix.of fun i Z => m (i, Z)).rank = d + 1) ∧
    ∃ c : Fac v → Fin (d + 1) → NF v T → ℝ, (∀ h k, Reg (Subtype.val : NF v T → V × Fac v → ℝ) (c h k)) ∧ ∀ (m : NF v T) h i, m.1 (i, h) = ∑ k, c h k m * m.1 (i, g k) := by
  classical
  have dt : ∀ m ∈ NF v T, (Matrix.of fun i k => m (a i, g k)).det ≠ 0 := fun m hm q => by
    obtain ⟨x, x0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.2 q
    refine x0 (funext (Fintype.linearIndependent_iff.1 (A.li hv F hm.1 (NF.dim hm)).1 x ((A.li hv F hm.1 (NF.dim hm)).2.2 _ fun k => ?_)))
    rw [map_sum]
    have := congrFun hx k
    simpa [Matrix.vecMul, dotProduct, fr_xr] using this
  refine ⟨fun m hm => ⟨fun i k h => hm.1.zero _ _ (A.tri0 F h), fun i => (hm.1.pos _ _ (A.out i)).ne', by rw [PT4.GConv.rank_R]; exact pat_dim hv hm.1 (NF.dim hm)⟩,
    fun h k m => lam a g h k m.1, fun h k => ?_, fun m h i => ?_⟩
  · let N : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (V × Fac v) ℚ) := Matrix.of fun i k => X (a i, g k)
    have eN : ∀ m : V × Fac v → ℝ, (AlgHom.mapMatrix (aeval m : MvPolynomial (V × Fac v) ℚ →ₐ[ℚ] ℝ)) N = Matrix.of fun i k => m (a i, g k) := fun m => by ext i k; simp [N]
    refine ⟨∑ i, N.adjugate k i * X (a i, h), N.det, fun m => ⟨?_, ?_⟩⟩
    · rw [AlgHom.map_det, eN]; exact dt _ m.2
    · have e2 : ∀ i, aeval m.1 (N.adjugate k i) = (Matrix.of fun i k => m.1 (a i, g k)).adjugate k i := fun i => by rw [← eN m.1, ← AlgHom.map_adjugate]; rfl
      rw [AlgHom.map_det, eN, map_sum]
      simp only [map_mul, aeval_X, e2]
      show ((Matrix.of fun i k => m.1 (a i, g k))⁻¹.mulVec fun i => m.1 (a i, h)) k = _
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]; rfl
  · have hN : (Matrix.of fun i k => m.1 (a i, g k)).mulVec (fun k => lam a g h k m.1) = fun i => m.1 (a i, h) := by
      show Matrix.mulVec _ ((Matrix.of fun i k => m.1 (a i, g k))⁻¹.mulVec _) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (dt _ m.2).isUnit, Matrix.one_mulVec]
    have key : fr m.1 h = ∑ k, lam a g h k m.1 • fr m.1 (g k) := by
      refine LinearMap.ext_on_range (A.li hv F m.2.1 (NF.dim m.2)).2.1 fun l => ?_
      rw [LinearMap.sum_apply]
      have := congrFun hN l
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
      show m.1 (a l, h) = ∑ k, lam a g h k m.1 * m.1 (a l, g k)
      rw [← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have := LinearMap.congr_fun key (xr m.1 i)
    rw [LinearMap.sum_apply] at this
    exact this

/-! ## 4. Each matrix in S comes from a realization -/
/-- STEP st:slack2, for all choices of the facet forms and for each d. -/
theorem slack2_gen [Finite V] (hv : IsPolytope v) {t : Fin (d + 2) → Set V} (F : CFlag v t) {a : Fin (d + 1) → V} {g : Fin (d + 1) → Fac v} (A : Along v t a g) {m : V × Fac v → ℝ} (p : Pos v m) (hd : finrank ℝ (R m) ≤ d + 1) :
    ∃ (w : PT4.G.Real v) (B : Eh d ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (c : V → ℝ), (∀ i, 0 < c i ∧ B (1, w.1 i) = c i • fun k => m (i, g k)) ∧ IsSlack w.1 m := by
  obtain ⟨z, hz⟩ := whole hv
  obtain ⟨h1, h2, h3⟩ := real_of hv hz p hd
  have fE : finrank ℝ (R m) = d + 1 := pat_dim hv p hd
  have ip : Function.Injective (ps z m) := by
    rw [injective_iff_map_eq_zero]; exact fun y hy => hz m p hd y (by rw [Set.image_univ, xr_span]; trivial) hy
  let P : R m ≃ₗ[ℝ] Eh d := LinearEquiv.ofInjectiveOfFinrankEq (ps z m) ip (by rw [fE, PT4Fin.finrank_Eh])
  have iL : Function.Injective (LinearMap.pi fun k => fr m (g k)) := by
    rw [injective_iff_map_eq_zero]; exact fun y hy => (A.li hv F p hd).2.2 y fun k => congrFun hy k
  let L : R m ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.pi fun k => fr m (g k)) iL (by rw [fE, finrank_fin_fun])
  have e : ∀ i, P.symm (1, ch z m i) = (∑ Z, m (i, Z))⁻¹ • xr m i := fun i => by
    rw [LinearEquiv.symm_apply_eq, map_smul]
    show _ = (∑ Z, m (i, Z))⁻¹ • ps z m (xr m i)
    rw [ps_xr z p, inv_smul_smul₀ (row_pos p i).ne']
  refine ⟨⟨ch z m, h1, h2⟩, P.symm.trans L, fun i => (∑ Z, m (i, Z))⁻¹, fun i => ⟨inv_pos.2 (row_pos p i), ?_⟩, h3⟩
  show L (P.symm (1, ch z m i)) = _
  rw [e, map_smul]; rfl

/-- STEP st:slack2. "Let m in S.
HAND PROOF. Let R be the space spanned by the rows of m; its dimension is d + 1. The coordinate form at the column of a facet g is 0 at the rows of the names in g and positive at the other rows. By `Along.li` the d + 1 columns g_0, ..., g_d are coordinates on R. So the vectors x_a are the vertices of this cone in the coordinates g_k. The slice where the sum of all columns is 1 is a
realization w of P, and x_a is a positive multiple of the vector (1, w_a) in suitable linear coordinates. The columns of m are forms of the facets at the rows, so by the uniqueness of facet forms up to a positive factor
m(a, g) = r_a s_g M_w(a, g). So m is the matrix with the entry 1 on T in the class of M_w; there is only one, since T is a spanning forest.
FIDELITY. `B` is the linear bijection between R x R^d and R^{d+1} that takes the vector (1, w_a) to c_a x_a, c_a > 0. "With the normalized matrix m" is: m is in the class of M_w up to positive scaling of the rows and columns, and each m' in S in this class is m.
The degree is n + 1, that is d >= 1 as in the paper; `slack2_gen` is the same for each d >= 0 and each choice of forms. The route differs from the paper at one place: the paper uses induction on d for the faces of the cone, Lean the count of ranks. -/
theorem slack2 [Fintype V] {n : ℕ} {v : V → Fin (n + 1) → ℝ} (hv : IsPolytope v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) {k : Fac v → V} (hk : ∀ g, k g ∉ g.1)
    {t : Fin (n + 1 + 2) → Set V} (F : CFlag v t) {a : Fin (n + 1 + 1) → V} {g : Fin (n + 1 + 1) → Fac v} (A : Along v t a g) {m : V × Fac v → ℝ} (hm : m ∈ NF v T) :
    ∃ (w : PT4.G.Real v) (B : Eh (n + 1) ≃ₗ[ℝ] (Fin (n + 1 + 1) → ℝ)) (c : V → ℝ), (∀ i, 0 < c i ∧ B (1, w.1 i) = c i • fun j => m (i, g j)) ∧
      (∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, m (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)) ∧
      ∀ m' ∈ NF v T, (∃ (r : V → ℝ) (s : Fac v → ℝ), (∀ a, 0 < r a) ∧ (∀ g, 0 < s g) ∧ ∀ a g, m' (a, g) = r a * s g * Mw (v := v) w.1 k (a, g)) → m' = m := by
  obtain ⟨w, B, c, h1, h2⟩ := slack2_gen hv F A hm.1 (NF.dim hm)
  have sM := Mw_slack w hk
  refine ⟨w, B, c, h1, (slack_scale hv w w sM.1 hm.1 sM.2 h2).1 (PT4.G.proj_refl _), fun m' hm' ⟨r, s, r0, s0, e⟩ => ?_⟩
  have s' : IsSlack w.1 m' := by
    obtain ⟨k0, b, k1, hb⟩ := sM.2
    refine ⟨fun i => r i * k0 i, fun Z => s Z • b Z, fun i => mul_pos (r0 i) (k1 i), fun i Z => ?_⟩
    rw [e, hb]; show _ = r i * k0 i * (s Z * b Z (1, w.1 i)); ring
  exact slack_unique hT w hm'.1 hm.1 s' h2 hm'.2.2 hm.2.2

end steps

end PL.M5
