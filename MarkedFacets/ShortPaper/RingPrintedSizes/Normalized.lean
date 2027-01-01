/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.ShortPaper.RingPrintedSizes.Facets
public import Library.PrintedRing.Planes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- COPY FOR THE SHORT PAPER. This file is the file of the same name in `Library/PrintedRing/` of the release marked-facets-lean v2.4, with one change: the numbers of the layout `lay` are those of Section 7 of the short paper, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20, in place of the numbers of the base host of the longer text with H = 9. The imports and the comments are changed to fit. Where the comment below names Theorem J, a step, or one of the Sections A.2, A.3 and A.10, it means the longer text; in the short paper the theorem is Theorem 2 and its proof is in Section 10. -/

/-!
# From the solutions to the normalized matrices

=== SOURCE
Section A.10, proof of (R2), the map x ↦ m(x): the values of the facet forms at the vectors of a solution x, scaled to 1 on the spanning forest; the map is natural; and x is read off from m(x): the quotient of four entries is z / (3(z - 2)) for each column z.

=== HAND PROOF
A normalized matrix over (A, Ω) is a matrix with 0 at the incidences, 1 on the forest T, all minors of size d + 2 equal to 0, and positive at the points of Ω off the incidences (`NR`). `Rel x M`: M(i, Z) = u(i) (w(Z) · x(i)) with units u(i): M is a scaled table of linear forms at the vectors x.
(1) `norm_ex`. Let forms w(Z) be given that are 0 at x(i) for i in Z and positive at the points for i not in Z. The entries w(Z) · x(i) off the incidences are units, so the forest T gives units a(i), b(Z) with a(i) (w(Z) · x(i)) b(Z) = 1 on T. At a point p the signs of a(i) and b(Z) are equal on the edges of T, so on each non-incidence; so the scaled matrix is positive there. A product of matrices of the sizes (d + 2, d + 1), (d + 1, d + 2) has determinant 0.
(2) `form_mult`. A flag gives d elements j(k) of Z and, with one more element i₀ not in Z, d + 1 vectors that are a basis at each point, because the matrix of the entries of M on d + 1 facets is triangular with positive diagonal. So a form that is 0 on x(j), j in Z, is a multiple of w(Z).
(3) `norm_uniq`. If M and M' are both related to x, then M'(i, Z) = a(i) c(Z) M(i, Z) by (2). On T a(i) c(Z) = 1, so this is true on all non-incidences.
(4) `read_off`. The vectors of the sides 0 and 1 of the first polygon are x₀ = (0, -1, 1, 0, 0) and x₁ = (2, -3, 1, 0, 0). A cell of the column with the number z has the values z(z - 1), (z - 1)(z - 2), and a cell of the column 3 has the values 6, 2. So with X = M(x₀, Z) M(x₁, Z₃), Y = M(x₁, Z) M(x₀, Z₃) we get Y z = 3 X (z - 2), and 3X - Y is a unit since z - 1 is one: z = 6X / (3X - Y).

=== STATEMENTS
`NR`, `Rel`, **`norm_ex`**, `form_mult`, **`norm_uniq`**, **`read_off`**, `xR_map`.
FIDELITY. The conditions of `NR` are the equations of C_P (`slackEqs` of the release) and the positivity of M(P). `read_off` gives z_i + h, h the integer part of the column of the variable i, from four entries.
-/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.GConv

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

open PT4.SlackRing (RealPointed scale_units flag_fac col_cell cell_fac)
open PU6 (IsPolytope)

section general

variable {A : Type} [CommRing A] {Ω : Set (A →+* ℝ)} {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)}

/-- A NORMALIZED MATRIX OVER A RING WITH POINTS -/
structure NR (Ω : Set (A →+* ℝ)) (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ Fac v)) (M : V × Fac v → A) : Prop where
  zero : ∀ i (Z : Fac v), i ∈ Z.1 → M (i, Z) = 0
  one : ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1
  minor : ∀ (a : Fin (d + 1 + 1) → V) (b : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => M (a s, b l)).det = 0
  pos : ∀ p ∈ Ω, ∀ i (Z : Fac v), i ∉ Z.1 → 0 < p (M (i, Z))

omit [Finite V] in
theorem NR.posM {M : V × Fac v → A} (h : NR Ω v T M) {p : A →+* ℝ} (hp : p ∈ Ω) : PT4.GConv.Pos v fun q => p (M q) :=
  ⟨fun i Z hi => by rw [h.zero i Z hi, map_zero], h.pos p hp⟩

omit [Finite V] in
theorem NR.map {M : V × Fac v → A} (h : NR Ω v T M) {B : Type} [CommRing B] {Ω' : Set (B →+* ℝ)} (g : A →+* B) (hg : ∀ p ∈ Ω', p.comp g ∈ Ω) : NR Ω' v T fun q => g (M q) where
  zero i Z hi := by rw [h.zero i Z hi, map_zero]
  one i Z ht := by rw [h.one i Z ht, map_one]
  minor a b := by
    have := congrArg g (h.minor a b)
    rw [RingHom.map_det, map_zero] at this; exact this
  pos p hp i Z hi := h.pos _ (hg p hp) i Z hi

/-- M is a table of linear forms at the vectors x, scaled by units -/
def Rel {n : ℕ} (x : V → Fin n → A) (M : V × Fac v → A) : Prop := ∃ (u : V → A) (w : Fac v → Fin n → A), (∀ i, IsUnit (u i)) ∧ ∀ i Z, M (i, Z) = u i * (w Z ⬝ᵥ x i)

omit [Finite V] in
theorem Rel.map {n : ℕ} {x : V → Fin n → A} {M : V × Fac v → A} (h : Rel x M) {B : Type} [CommRing B] (g : A →+* B) : Rel (fun i j => g (x i j)) fun q => g (M q) := by
  obtain ⟨u, w, hu, e⟩ := h
  exact ⟨fun i => g (u i), fun Z j => g (w Z j), fun i => (hu i).map g, fun i Z => by show g (M (i, Z)) = _; rw [e, map_mul]; congr 1; simp [dotProduct, map_sum]⟩

/-- THE NORMALIZED MATRIX OF VECTORS WITH FACET FORMS -/
theorem norm_ex (H : RealPointed A Ω) (hT : SpanForest T (graph v)) {x : V → Fin (d + 1) → A}
    (hw : ∀ Z : Fac v, ∃ w : Fin (d + 1) → A, (∀ i ∈ Z.1, w ⬝ᵥ x i = 0) ∧ ∀ i, i ∉ Z.1 → ∀ p ∈ Ω, 0 < p (w ⬝ᵥ x i)) : ∃ M, NR Ω v T M ∧ Rel x M := by
  classical
  choose w w0 w1 using hw
  obtain ⟨a, b, hab⟩ := scale_units hT (fun i Z => w Z ⬝ᵥ x i) fun i Z hi => H.unit _ fun p hp => (w1 Z i hi p hp).ne'
  refine ⟨fun q => (a q.1 : A) * (w q.2 ⬝ᵥ x q.1) * b q.2, ⟨fun i Z hi => ?_, fun i Z ht => hab i Z ht, fun s l => ?_, fun p hp i Z hi => ?_⟩, fun i => a i, fun Z => (b Z : A) • w Z, fun i => (a i).isUnit, fun i Z => ?_⟩
  · show (a i : A) * (w Z ⬝ᵥ x i) * b Z = 0
    rw [w0 Z i hi, mul_zero, zero_mul]
  · rw [show (Matrix.of fun s' l' => (a (s s') : A) * (w (l l') ⬝ᵥ x (s s')) * b (l l')) = (Matrix.of fun s' k => (a (s s') : A) * x (s s') k) * (Matrix.of fun k l' => w (l l') k * b (l l')) from ?_]
    · exact PT4.LocSco.det_fac _ _
    · ext s' l'
      rw [Matrix.mul_apply, Matrix.of_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by simp only [Matrix.of_apply]; ring
  · let F : V ⊕ Fac v → SignType := fun y => Sum.elim (fun i => SignType.sign (p (a i))) (fun Z => SignType.sign (p (b Z))) y
    have na : ∀ i, p (a i) ≠ 0 := fun i => ((a i).isUnit.map p).ne_zero
    have nb : ∀ Z, p (b Z) ≠ 0 := fun Z => ((b Z).isUnit.map p).ne_zero
    have eq_of : ∀ i Z, 0 < p (a i) * p (b Z) ↔ SignType.sign (p (a i)) = SignType.sign (p (b Z)) := fun i Z => by
      rcases lt_or_gt_of_ne (na i) with x | x <;> rcases lt_or_gt_of_ne (nb Z) with y | y
      · simp [sign_neg x, sign_neg y, mul_pos_of_neg_of_neg x y]
      · simp [sign_neg x, sign_pos y, (mul_neg_of_neg_of_pos x y).le]
      · simp [sign_pos x, sign_neg y, (mul_neg_of_pos_of_neg x y).le]
      · simp [sign_pos x, sign_pos y, mul_pos x y]
    have edge : ∀ i Z, T.Adj (.inl i) (.inr Z) → F (.inl i) = F (.inr Z) := fun i Z ht => by
      refine (eq_of i Z).1 ?_
      have k := congrArg p (hab i Z ht)
      rw [map_mul, map_mul, map_one] at k
      have k' := w1 Z i ((graph_adj i Z).1 (hT.1 ht)) p hp
      by_contra q
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 q)) k'.le
      linarith
    have e2 : F (.inl i) = F (.inr Z) := forest_const hT F (fun y y' hab => by
      rcases graph_cases (hT.1 hab) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
      · exact edge i Z hab
      · exact (edge i Z hab.symm).symm) ((graph_adj i Z).2 hi)
    have := mul_pos ((eq_of i Z).2 e2) (w1 Z i hi p hp)
    show 0 < p ((a i : A) * (w Z ⬝ᵥ x i) * b Z)
    rw [map_mul, map_mul]; linarith
  · rw [smul_dotProduct, smul_eq_mul]; ring

/-- A FORM THAT IS 0 AT THE VECTORS OF A FACET IS A MULTIPLE OF THE FORM OF THE FACET -/
theorem form_mult (hv : IsPolytope v) (H : RealPointed A Ω) {x : V → Fin (d + 1) → A} {M : V × Fac v → A} (hM : NR Ω v T M) {u : V → A} {w : Fac v → Fin (d + 1) → A}
    (e : ∀ i Z, M (i, Z) = u i * (w Z ⬝ᵥ x i)) (Z : Fac v) {w' : Fin (d + 1) → A} (h0 : ∀ i ∈ Z.1, w' ⬝ᵥ x i = 0) : ∃ c : A, w' = c • w Z := by
  obtain ⟨j, j1, j2⟩ := flag_fac hv Z
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ Z.1 := by
    by_contra k; push Not at k
    exact Z.2.2.1 (Set.eq_univ_of_forall k)
  obtain ⟨z, hz⟩ := j2 i0 hi0
  let s : Fin (d + 1) → V := Fin.snoc j i0
  have hB : IsUnit (Matrix.of fun k => x (s k)).det := det_unitR H _ fun p hp q => by
    apply hz _ (hM.posM hp)
    have : (Matrix.of fun k l => p (M (s k, z l))) = (Matrix.diagonal fun k => p (u (s k))) * ((Matrix.of fun k => x (s k)).map p * (Matrix.of fun j l => p (w (z l) j))) := by
      ext k l
      rw [Matrix.diagonal_mul, Matrix.mul_apply, Matrix.of_apply, e, map_mul]
      congr 1
      simp only [dotProduct, map_sum, map_mul, Matrix.map_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    show (Matrix.of fun k l => p (M (s k, z l))).det = 0
    rw [this, Matrix.det_mul, Matrix.det_mul, q, zero_mul, mul_zero]
  have u0 : IsUnit (w Z ⬝ᵥ x i0) := by
    have : IsUnit (M (i0, Z)) := H.unit _ fun p hp => (hM.pos p hp i0 Z hi0).ne'
    rw [e] at this; exact isUnit_of_mul_isUnit_right this
  obtain ⟨n, hn⟩ := u0.exists_left_inv
  refine ⟨(w' ⬝ᵥ x i0) * n, sub_eq_zero.1 ?_⟩
  have k : (Matrix.of fun k => x (s k)) *ᵥ (w' - ((w' ⬝ᵥ x i0) * n) • w Z) = 0 := by
    funext k
    show x (s k) ⬝ᵥ (w' - ((w' ⬝ᵥ x i0) * n) • w Z) = 0
    rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · have : s (Fin.last d) = i0 := Fin.snoc_last (α := fun _ => V) i0 j
      rw [this]; linear_combination -(w' ⬝ᵥ x i0) * hn
    · have es : s l.castSucc = j l := Fin.snoc_castSucc (α := fun _ => V) i0 j l
      have z1 : w Z ⬝ᵥ x (j l) = 0 := by
        have k1 := hM.zero _ Z (j1 l)
        rw [e] at k1
        obtain ⟨z', hz'⟩ := j2 i0 hi0
        -- the factor u is a unit since the entry of another facet is not 0
        have ul : IsUnit (u (j l)) := by
          refine H.unit _ fun p hp q => hz' _ (hM.posM hp) (Matrix.det_eq_zero_of_row_eq_zero l.castSucc fun m => ?_)
          show p (M (s l.castSucc, z' m)) = 0
          rw [es, e, map_mul, q, zero_mul]
        exact ul.mul_right_eq_zero.1 k1
      rw [es, h0 _ (j1 l), z1, mul_zero, sub_zero]
  have := congrArg (fun y => (Matrix.of fun k => x (s k))⁻¹ *ᵥ y) k
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB] using this

/-- THE NORMALIZED MATRIX OF VECTORS IS UNIQUE -/
theorem norm_uniq (hv : IsPolytope v) (H : RealPointed A Ω) (hT : SpanForest T (graph v)) {x : V → Fin (d + 1) → A} {M M' : V × Fac v → A} (hM : NR Ω v T M) (hM' : NR Ω v T M') (r : Rel x M) (r' : Rel x M') : M = M' := by
  classical
  obtain ⟨u, w, hu, e⟩ := r
  obtain ⟨u', w', hu', e'⟩ := r'
  have wz : ∀ Z : Fac v, ∀ i ∈ Z.1, w' Z ⬝ᵥ x i = 0 := fun Z i hi => by
    have k := hM'.zero i Z hi; rw [e'] at k; exact (hu' i).mul_right_eq_zero.1 k
  choose c hc using fun Z => form_mult hv H hM e Z (wz Z)
  let a : V → Aˣ := fun i => (hu' i).unit * (hu i).unit⁻¹
  have key : ∀ i Z, M' (i, Z) = (a i : A) * c Z * M (i, Z) := fun i Z => by
    rw [e', e, hc Z, smul_dotProduct, smul_eq_mul]
    have : ((hu i).unit⁻¹ : Aˣ) * u i = 1 := (hu i).val_inv_mul
    show u' i * (c Z * (w Z ⬝ᵥ x i)) = (u' i * ((hu i).unit⁻¹ : Aˣ)) * c Z * (u i * (w Z ⬝ᵥ x i))
    linear_combination -(u' i * c Z * (w Z ⬝ᵥ x i)) * this
  have uM : ∀ {M : V × Fac v → A}, NR Ω v T M → ∀ i (Z : Fac v), i ∉ Z.1 → IsUnit (M (i, Z)) := fun h i Z hi => H.unit _ fun p hp => (h.pos p hp i Z hi).ne'
  have uc : ∀ Z, IsUnit (c Z) := fun Z => by
    obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ Z.1 := by
      by_contra k; push Not at k
      exact Z.2.2.1 (Set.eq_univ_of_forall k)
    have := uM hM' i0 Z hi0
    rw [key] at this
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left this)
  let F : V ⊕ Fac v → Aˣ := fun y => Sum.elim (fun i => a i) (fun Z => (uc Z).unit⁻¹) y
  have edge : ∀ i Z, T.Adj (.inl i) (.inr Z) → F (.inl i) = F (.inr Z) := fun i Z ht => by
    have k := key i Z
    rw [hM'.one i Z ht, hM.one i Z ht, mul_one] at k
    exact mul_eq_one_iff_eq_inv.1 (Units.ext k.symm : a i * (uc Z).unit = 1)
  funext ⟨i, Z⟩
  by_cases hi : i ∈ Z.1
  · rw [hM.zero i Z hi, hM'.zero i Z hi]
  · have e2 : F (.inl i) = F (.inr Z) := forest_const hT F (fun y y' hab => by
      rcases graph_cases (hT.1 hab) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
      · exact edge i Z hab
      · exact (edge i Z hab.symm).symm) ((graph_adj i Z).2 hi)
    have e3 : (a i : A) * c Z = 1 := congrArg Units.val (mul_eq_one_iff_eq_inv.2 e2 : a i * (uc Z).unit = 1)
    rw [key, e3, one_mul]

end general

section

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] {E : ES I K J}

theorem xR_map (h : E.Ok) {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)} (H : RealPointed A Ω) {z : I → A} (S : SolR Ω E z) {B : Type} [CommRing B] [Algebra ℚ B] {Ω' : Set (B →+* ℝ)} (H' : RealPointed B Ω')
    (g : A →+* B) (hg : ∀ p ∈ Ω', p.comp g ∈ Ω) (N : ℕ) (i : Vz E N) (j : Fin 5) : g (xR E N z i j) = xR E N (fun i => g (z i)) i j := by
  have p : 0 < nc E N := Nat.pos_of_ne_zero (NeZero.ne _)
  rcases i with t | r | k
  · have ht := ZMod.val_lt t
    simp only [xR, gvecA, sideA]
    split_ifs with q
    · fin_cases j <;> simp [cR_map h H S H' g hg ht, cR_map h H S H' g hg q]
    · fin_cases j <;> simp [cR_map h H S H' g hg ht, cR_map h H S H' g hg p]
  · simp only [xR, gvecA, sideA]
    split_ifs with q <;> fin_cases j <;> simp [-ZMod.natCast_val]
  · exact eR_map h H S H' g hg k j

theorem polyS (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) : IsPolytope (PS N h hn h0) := PT4.Cls.poly_c (lay_grid N h h0 (hn v0 h0)).1 (lay_grid N h h0 (hn v0 h0)).2.1

/-- THE READ-OFF: each coordinate of the solution is a quotient of integer polynomials in four entries of the matrix -/
theorem read_off (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) (N : ℕ) {v0 : I → ℝ} (h0 : E.Sl v0) (i : I) : ∃ (i0 i1 : Vz E N) (Z Z3 : Fac (PS N h hn h0)), ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (z : I → A)
    (T : SimpleGraph (Vz E N ⊕ Fac (PS N h hn h0))) (M : Vz E N × Fac (PS N h hn h0) → A), RealPointed A Ω → SolR Ω E z → NR Ω (PS N h hn h0) T M → Rel (xR E N z) M →
    ((PT4.Gf.hp i : A) + z i) * (3 * (M (i0, Z) * M (i1, Z3)) - M (i1, Z) * M (i0, Z3)) = 6 * (M (i0, Z) * M (i1, Z3)) ∧ IsUnit (3 * (M (i0, Z) * M (i1, Z3)) - M (i1, Z) * M (i0, Z3)) := by
  obtain ⟨τ, t1, ct⟩ := cR_coord h N h0 i
  have big : 100 < nc E N := by show 100 < (lay E N).N1 + (lay E N).S.card + 100 + 1; omega
  obtain ⟨hA, hc, G0⟩ := lay_grid N h h0 (hn v0 h0)
  have vτ : ((τ : ℕ) : ZMod (nc E N)).val = τ := ZMod.val_cast_of_lt t1
  have v3 : ((3 : ℕ) : ZMod (nc E N)).val = 3 := ZMod.val_cast_of_lt (by omega)
  obtain ⟨r, hr⟩ := col_cell hA hc ((τ : ℕ) : ZMod (nc E N))
  obtain ⟨r', hr'⟩ := col_cell hA hc ((3 : ℕ) : ZMod (nc E N))
  obtain ⟨Z, hZ⟩ : ∃ Z : Fac (PS N h hn h0), ∀ i, i ∈ Z.1 → Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) ((τ : ℕ) : ZMod (nc E N)) r i := ⟨⟨_, cell_fac hA hc hr⟩, fun i hi => hi⟩
  obtain ⟨Z3, hZ3⟩ : ∃ Z : Fac (PS N h hn h0), ∀ i, i ∈ Z.1 → Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) ((3 : ℕ) : ZMod (nc E N)) r' i := ⟨⟨_, cell_fac hA hc hr'⟩, fun i hi => hi⟩
  refine ⟨.inl ((0 : ℕ) : ZMod (nc E N)), .inl ((1 : ℕ) : ZMod (nc E N)), Z, Z3, fun A _ _ Ω z T M H S hM hR => ?_⟩
  obtain ⟨u, w, hu, e⟩ := hR
  have G := gridR h hn H S N h0
  have van : ∀ (s : ZMod (nc E N)) (q : ZMod (mm (lay E N).M1)), okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) s q →
      ∀ i, Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) s q i → tR (cR E N z s.val) (q.val : A) ⬝ᵥ xR E N z i = 0 := fun s q o i hi =>
    cellR G (ZMod.val_lt _) (ZMod.val_lt _) i (PT4.LocSb.form_c hA hc i o hi)
  have g0 : xR E N z (.inl ((0 : ℕ) : ZMod (nc E N))) = ![0, -1, 1, 0, 0] := by
    have v : ((0 : ℕ) : ZMod (nc E N)).val = 0 := ZMod.val_cast_of_lt (by omega)
    simp only [xR, gvecA, sideA, v, zero_add, show 1 < nc E N by omega, ite_true, cR_small h H S N (show 0 ≤ 4 by omega), cR_small h H S N (show 1 ≤ 4 by omega)]
    simp
  have g1 : xR E N z (.inl ((1 : ℕ) : ZMod (nc E N))) = ![2, -3, 1, 0, 0] := by
    have v : ((1 : ℕ) : ZMod (nc E N)).val = 1 := ZMod.val_cast_of_lt (by omega)
    simp only [xR, gvecA, sideA, v, show 1 + 1 < nc E N by omega, ite_true, cR_small h H S N (show 1 ≤ 4 by omega), cR_small h H S N (show 1 + 1 ≤ 4 by omega)]
    norm_num
  have hv := polyS h hn N h0
  obtain ⟨c, hc1⟩ := form_mult hv H hM e Z (w' := tR (cR E N z τ) (r.val : A)) fun i hi => by have := van _ _ hr i (hZ i hi); rw [vτ] at this; exact this
  obtain ⟨c', hc2⟩ := form_mult hv H hM e Z3 (w' := tR (cR E N z 3) (r'.val : A)) fun i hi => by have := van _ _ hr' i (hZ3 i hi); rw [v3] at this; exact this
  rw [e, e, e, e]
  have q1 : ∀ a b : A, tR a b ⬝ᵥ ![0, -1, 1, 0, 0] = a ^ 2 - a := fun a b => by rw [tR_dot]; simp; ring
  have q2 : ∀ a b : A, tR a b ⬝ᵥ ![2, -3, 1, 0, 0] = a ^ 2 - 3 * a + 2 := fun a b => by rw [tR_dot]; simp; ring
  have a0 := congrArg (· ⬝ᵥ xR E N z (.inl ((0 : ℕ) : ZMod (nc E N)))) hc1
  have a1 := congrArg (· ⬝ᵥ xR E N z (.inl ((1 : ℕ) : ZMod (nc E N)))) hc1
  have b0 := congrArg (· ⬝ᵥ xR E N z (.inl ((0 : ℕ) : ZMod (nc E N)))) hc2
  have b1 := congrArg (· ⬝ᵥ xR E N z (.inl ((1 : ℕ) : ZMod (nc E N)))) hc2
  simp only [smul_dotProduct, smul_eq_mul] at a0 a1 b0 b1
  rw [g0, q1] at a0 b0
  rw [g1, q2] at a1 b1
  rw [← g0] at a0 b0
  rw [← g1] at a1 b1
  rw [cR_small h H S N (show 3 ≤ 4 by omega)] at b0 b1
  rw [ct A Ω z H S] at a0 a1
  have hC : ∀ p ∈ Ω, 15 < p ((PT4.Gf.hp i : A) + z i) := fun p hp => by
    have ph : (15 : ℝ) ≤ (PT4.Gf.hp i : ℝ) := by
      have : 15 ≤ PT4.Gf.hp i := by unfold PT4.Gf.hp; omega
      exact_mod_cast this
    have := (S.bd p hp i).1
    rw [map_add, map_natCast]; linarith
  generalize (PT4.Gf.hp i : A) + z i = C at *
  generalize w Z ⬝ᵥ xR E N z (.inl ((0 : ℕ) : ZMod (nc E N))) = A0 at *
  generalize w Z ⬝ᵥ xR E N z (.inl ((1 : ℕ) : ZMod (nc E N))) = A1 at *
  generalize w Z3 ⬝ᵥ xR E N z (.inl ((0 : ℕ) : ZMod (nc E N))) = B0 at *
  generalize w Z3 ⬝ᵥ xR E N z (.inl ((1 : ℕ) : ZMod (nc E N))) = B1 at *
  have h0' := hu (.inl ((0 : ℕ) : ZMod (nc E N)))
  have h1' := hu (.inl ((1 : ℕ) : ZMod (nc E N)))
  generalize u (.inl ((0 : ℕ) : ZMod (nc E N))) = U0 at *
  generalize u (.inl ((1 : ℕ) : ZMod (nc E N))) = U1 at *
  push_cast at b0 b1
  -- the factors c, c' are units
  have uc : IsUnit c := isUnit_of_mul_isUnit_left (show IsUnit (c * A0) by
    rw [← a0]; exact H.unit _ fun p hp => by have := hC p hp; rw [map_sub, map_pow]; nlinarith)
  have uc' : IsUnit c' := isUnit_of_mul_isUnit_left (show IsUnit (c' * B0) by
    rw [← b0]; exact H.unit _ fun p hp => by norm_num [map_ofNat])
  have l1 : (c * c') * (3 * (U0 * A0 * (U1 * B1)) - U1 * A1 * (U0 * B0)) = (U0 * U1) * (12 * (C - 1)) := by
    linear_combination (-3 * U0 * U1 * c' * B1) * a0 + (U0 * U1 * c' * B0) * a1 + (-3 * U0 * U1 * (C ^ 2 - C)) * b1 + (U0 * U1 * (C ^ 2 - 3 * C + 2)) * b0
  have l2 : (c * c') * (6 * (U0 * A0 * (U1 * B1))) = (U0 * U1) * (12 * (C ^ 2 - C)) := by
    linear_combination (-6 * U0 * U1 * c' * B1) * a0 + (-6 * U0 * U1 * (C ^ 2 - C)) * b1
  constructor
  · refine (uc.mul uc').mul_left_cancel ?_
    linear_combination C * l1 - l2
  · refine isUnit_of_mul_isUnit_right (x := c * c') ?_
    rw [l1]
    exact (h0'.mul h1').mul (H.unit _ fun p hp => by have := hC p hp; rw [map_mul, map_sub, map_one, map_ofNat]; intro q; linarith)

end

end PT4.PrintedJ
