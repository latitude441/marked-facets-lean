/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointFaces
public import Library.FacetFamilyDim.Forms
public import Library.FacetEveryType.Alg
public import Library.FacetEveryDimension.Prism
public import Library.FacetFamilyEveryType.Depth
public import Library.Restrict.Slack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
S = {t : t^2 > 0}. The triangle has the vectors u_1, u_2, u_3, the tetrahedron x_1, x_2, x_3 = u_1 + u_2 - 2 u_3 + x_1 + t x_2, x_4 = u_1 - 2 u_2 + u_3 + t x_1 + 2 t^2 x_2.

Position. For a = 3|t|/2 the form (0,0,0,a,1) is 0 on the triangle and has the values a, 1, a + t, t a + 2 t^2 > 0 on the tetrahedron; (1,1,1,0,0) is 0 on the tetrahedron and 1 on the triangle (`forms_both`, `pos_a`).

Realized. By `joint_faces_every_dimension` it is enough to show that the family is contractible over a model. Take S' = {(t,s) : s^2 = t^2, s > 0}, where s = |t| is a coordinate, and a = 3s/2. With c = 1/(a + t), e = 1/(t a + 2 t^2) and the scaled vectors
x̂_1 = x_1/a, x̂_2 = x_2, x̂_3 = c x_3, x̂_4 = e x_4 the vectors R = (c_1 - p, u_2 - u_1, u_3 - u_1, x̂_2 - x̂_1) are a basis of ker σ (`sigma_R`), and in this basis (`frame_both`) the frames are
  M_1 : the columns e_1, e_2, e_3;   M_2 : the columns -e_1, e_4, (0, c, -2c, tc), (0, -2e, e, 2t^2 e).
Here c_2 - p = -(c_1 - p), because there are two faces. Replace c by 1 - τ + τc and e by 1 - τ + τe in the second and third row, and multiply the last entries by τ. The columns stay independent, because c e - 4 c e = -3 c e is not 0 (`Bm_in`), and the first columns
stay e_1 and -e_1. For τ = 0 the matrices are constant, with the same constant on both components of S'.

Not without a model (`six_not`). Suppose that there are polytopes W(t) with one face lattice and coordinates regular on S, a linear bijection T for each t, and factors α_i, β_k > 0 such that the marked vertices have the vectors α_i T u_i and β_k T x_k. The two linear
relations of the seven vectors have regular coefficients after division by one of them (`reg_solve`), and this shows that β_2/β_1 is regular on S. There is a regular form ℓ of the marked triangle: it is 0 on the triangle and positive at the other vertices (`reg_face`).
So ℓ∘T = (0,0,0,a',b') with a', b' > 0, and r = a'/b' is a positive regular function on S. At x_3 and x_4 we get r + t > 0 and t r + 2 t^2 > 0. For t < 0 this says -2 < r/t < -1. The quotient r/t of two polynomials in t is bounded on one side of 0, so it has
no pole at 0 and its limit there is in [-2,-1]; so r < 0 for small t > 0, a contradiction. In the file this last step is `no_quot`, by descent on the degree of the denominator (`desc`).

=== FIDELITY
Printed (Example 12.1): "Let $d=4$ and $S=\{t\in\R:\ t^2>0\}$. [...] This is a regular family of systems on $S$. It is realized, but not without a model, that is, not with $S'=S$ and $\theta=\mathrm{id}$ in the definition of ``realized''."
Lean: `model_needed` has five clauses: S is basic; S is not empty; the two lists are a regular family of systems of faces of 4-polytopes, of the dimensions 2 and 3; it is realized; it is not realized without a model. `not_without_model` is the last clause alone. `contractible_both` is a sentence of the part "It is realized": "The constant is the same on both components of S'. So the pull-back to S' is contractible, and by Theorem I the family on S is realized."
Differences of the words:
1. S is a set of functions on a one-point set (`Unit → ℝ`), that is, of real numbers t = y (). The coordinates of ℝ^5 are in the order u_1, u_2, u_3, x_1, x_2.
2. The marked faces have the index 0 (triangle) and 1 (tetrahedron), `dims` is 2, 3. The face list is the set of all subsets, as for a simplex.
3. `IsRealizedWithoutModel` is `IsRealized` with S' = S and θ = id: there is a homeomorphism Θ from the shape space of P to S, regular in both directions, with the same condition on the realizations. The other clauses are the same.
4. `contractible_both` is a statement over the model S' = {(t,s) : s^2 = t^2, s > 0}, and not over S itself, as in the paper: the pull-back of the family to S' is contractible, with one constant for all points of S', so with the same constant on both components of S'. The homeomorphism θ from S' onto S is `theta`, (t,s) ↦ t; its inverse is t ↦ (t,|t|). No theorem of this file says that the family over S itself is contractible.
No cited theorem and no hypothesis. Axioms: propext, Classical.choice, Quot.sound.
Reader. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the words SAME and DIFFERENT are the result. `model_needed` SAME. `not_without_model` SAME for the part "not without a model". `contractible_both` DIFFERENT from the text that this reader had, which spoke of S itself. The paper now prints the model, as in Lean; no second reader has compared this new sentence with the theorem.
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Noc
open PT4.Ari PT4.Dm PT4.Dma.C1

variable {D : ℕ}

theorem facA_li {a : ℕ} {g : Fin (a + 1) → EV (D + 2)} (li : LinearIndependent ℝ g) : FacA a Set.univ g := by
  classical
  have fc : ∀ Z, Fc g Z := fun Z => by
    obtain ⟨q, hq⟩ := PT4.Dx.form_liN li fun v => if v ∈ Z then 0 else 1
    exact ⟨q, fun v hv => by rw [hq, ite_eq_left hv], fun v hv => by rw [hq, ite_eq_right hv]; exact one_pos⟩
  exact ⟨by rw [finrank_span_eq_card li, Fintype.card_fin], fc _, fun _ => fc _, fun Z => ⟨fun _ => trivial, fun _ => fc Z⟩⟩

end PT4.Noc

namespace PT4.Fac
open PT4.Dm PT4.Dm.Prm PT4.Fdm PT4.GConv
open PT4.Fp (Reg)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.iv)
open PT4Fin (Eh hom)
open PU6 (IsPolytope IsFace IsCombIso)

/-! ## The quotient -/

theorem desc (n : ℕ) : ∀ p q : Polynomial ℝ, q.natDegree ≤ n → (∀ t : ℝ, t < 0 → p.eval t ^ 2 + 3 * (p.eval t * q.eval t) + 2 * q.eval t ^ 2 ≤ 0) → (∀ t : ℝ, 0 < t → 0 ≤ p.eval t * q.eval t) → q = 0 := by
  induction n with
  | zero | succ n ih =>
    intro p q hn h1 h2
    have c1 : Continuous fun t => p.eval t ^ 2 + 3 * (p.eval t * q.eval t) + 2 * q.eval t ^ 2 := by fun_prop
    have c2 : Continuous fun t => p.eval t * q.eval t := by fun_prop
    have a1 : p.eval 0 ^ 2 + 3 * (p.eval 0 * q.eval 0) + 2 * q.eval 0 ^ 2 ≤ 0 := by
      have := closure_minimal (s := Set.Iio (0 : ℝ)) (t := {t | p.eval t ^ 2 + 3 * (p.eval t * q.eval t) + 2 * q.eval t ^ 2 ≤ 0}) (fun t ht => h1 t ht) (isClosed_le c1 continuous_const)
      rw [closure_Iio] at this; exact this (Set.mem_Iic.2 le_rfl)
    have a2 : 0 ≤ p.eval 0 * q.eval 0 := by
      have := closure_minimal (s := Set.Ioi (0 : ℝ)) (t := {t | 0 ≤ p.eval t * q.eval t}) (fun t ht => h2 t ht) (isClosed_le continuous_const c2)
      rw [closure_Ioi] at this; exact this (Set.mem_Ici.2 le_rfl)
    have q0 : q.eval 0 = 0 := by nlinarith [sq_nonneg (p.eval 0), sq_nonneg (q.eval 0)]
    have p0 : p.eval 0 = 0 := by nlinarith [sq_nonneg (p.eval 0), sq_nonneg (q.eval 0)]
    obtain ⟨q', rfl⟩ : (Polynomial.X : Polynomial ℝ) ∣ q := Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact q0)
    obtain ⟨p', rfl⟩ : (Polynomial.X : Polynomial ℝ) ∣ p := Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact p0)
    by_contra k
    have k' : q' ≠ 0 := fun e => k (by rw [e, mul_zero])
    rw [Polynomial.natDegree_X_mul k'] at hn
    first
    | omega
    | refine k' (ih p' q' (by omega) (fun t ht => ?_) fun t ht => ?_)
      · have := h1 t ht
        simp only [Polynomial.eval_mul, Polynomial.eval_X] at this
        have t2 : 0 < t ^ 2 := by have := ht.ne; positivity
        have e : (t * p'.eval t) ^ 2 + 3 * (t * p'.eval t * (t * q'.eval t)) + 2 * (t * q'.eval t) ^ 2 = t ^ 2 * (p'.eval t ^ 2 + 3 * (p'.eval t * q'.eval t) + 2 * q'.eval t ^ 2) := by ring
        rw [e] at this
        by_contra m; push Not at m
        have := mul_pos t2 m; linarith
      · have := h2 t ht
        simp only [Polynomial.eval_mul, Polynomial.eval_X] at this
        have t2 : 0 < t ^ 2 := by have := ht.ne; positivity
        have e : t * p'.eval t * (t * q'.eval t) = t ^ 2 * (p'.eval t * q'.eval t) := by ring
        rw [e] at this
        by_contra m; push Not at m
        have := mul_neg_of_pos_of_neg t2 m; linarith

/-- the polynomial of one variable -/
theorem to_poly (p : MvPolynomial Unit ℚ) : ∃ P : Polynomial ℝ, ∀ t : ℝ, P.eval t = ev (fun _ => t) p := by
  refine ⟨MvPolynomial.aeval (fun _ => Polynomial.X) p, fun t => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [ev, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [ev, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, Polynomial.eval_X] at *; rw [hp]

theorem no_quot (p q : MvPolynomial Unit ℚ) (h0 : ∀ t : ℝ, t ≠ 0 → ev (fun _ => t) q ≠ 0) (h1 : ∀ t : ℝ, t < 0 → -2 < ev (fun _ => t) p / ev (fun _ => t) q ∧ ev (fun _ => t) p / ev (fun _ => t) q < -1)
    (h2 : ∀ t : ℝ, 0 < t → 0 < ev (fun _ => t) p / ev (fun _ => t) q) : False := by
  obtain ⟨P, hP⟩ := to_poly p
  obtain ⟨Q, hQ⟩ := to_poly q
  have : Q = 0 := desc Q.natDegree P Q le_rfl (fun t ht => by
    rw [hP, hQ]
    obtain ⟨a, b⟩ := h1 t ht
    have n := h0 t ht.ne
    set x := ev (fun _ => t) p; set z := ev (fun _ => t) q
    have e : x = x / z * z := by field_simp
    have : 0 < z ^ 2 := by positivity
    have : (x / z + 1) * (x / z + 2) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have e2 : x ^ 2 + 3 * (x * z) + 2 * z ^ 2 = (x / z + 1) * (x / z + 2) * z ^ 2 := by field_simp; ring
    rw [e2]; exact (mul_neg_of_neg_of_pos this (by positivity)).le) fun t ht => by
    rw [hP, hQ]
    have a := h2 t ht
    have n := h0 t ht.ne'
    set x := ev (fun _ => t) p; set z := ev (fun _ => t) q
    have e2 : x * z = x / z * z ^ 2 := by field_simp
    rw [e2]; positivity
  have h := h0 1 one_ne_zero
  rw [← hQ, this, Polynomial.eval_zero] at h; exact h rfl

/-! ## Regular coefficients, regular forms of faces -/

section
variable {σ : Type} {E H : Finset (MvPolynomial σ ℚ)}

theorem reg_solve {n m : ℕ} {W : Basic E H → Fin n → EV m} {b : Basic E H → EV m} {c : Basic E H → Fin n → ℝ} (Wr : ∀ j k, Reg E H fun y => W y j k) (br : ∀ k, Reg E H fun y => b y k) (li : ∀ y, LinearIndependent ℝ (W y)) (h : ∀ y, b y = ∑ j, c y j • W y j) (j : Fin n) : Reg E H fun y => c y j := by
  let G : Basic E H → Matrix (Fin n) (Fin n) ℝ := fun y => Matrix.of fun i j => W y i ⬝ᵥ W y j
  have Gr : ∀ i j, Reg E H fun y => G y i j := fun i j => Reg.dot (Wr i) (Wr j)
  have Ga : ∀ y (z : Fin n → ℝ) i, (G y *ᵥ z) i = W y i ⬝ᵥ ∑ j, z j • W y j := fun y z i => by
    show ∑ j, (W y i ⬝ᵥ W y j) * z j = _
    rw [dotProduct_sum]; exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]
  have d : ∀ y, (G y).det ≠ 0 := fun y q => by
    obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
    refine z0 (funext fun j => ?_)
    refine Fintype.linearIndependent_iff.1 (li y) z (dotProduct_self_eq_zero.1 ?_) j
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_dotProduct, ← Ga, hz]; simp
  have e : ∀ y, c y = PT4.Pa.iv (G y) *ᵥ fun i => W y i ⬝ᵥ b y := fun y => by
    have : (fun i => W y i ⬝ᵥ b y) = G y *ᵥ c y := funext fun i => by rw [Ga, h y]
    rw [this, Matrix.mulVec_mulVec, PT4.Pa.iv_mul (d y), Matrix.one_mulVec]
  have e' : (fun y => c y j) = fun y => (PT4.Pa.iv (G y) *ᵥ fun i => W y i ⬝ᵥ b y) j := funext fun y => by rw [← e]
  rw [e']; exact Reg.dot (fun k => Reg.iv Gr d j k) fun k => Reg.dot (Wr k) br

variable {D : ℕ} {O : Type} [Fintype O] {F : Basic E H → O → Fin D → ℝ}

theorem reg_face (hD : 1 ≤ D) (hne : (Basic E H).Nonempty) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E H fun y => F y i k) {Z : Set O} (hZ : ∀ y, Vf (hom (F y)) Z) :
    ∃ f : Basic E H → Dual ℝ (Eh D), RegF E H f ∧ ∀ y i, 0 ≤ f y (hom (F y) i) ∧ (f y (hom (F y) i) = 0 ↔ i ∈ Z) := by
  classical
  let j0 : Basic E H := ⟨_, hne.some_mem⟩
  have h0 : Vf (hom (F j0)) ∅ := vf_empty _
  have hs : ∀ j Z, Vf (hom (F j0)) Z ↔ Vf (hom (F j)) Z := fun j Z => by
    have := hc j0 j Z
    rw [show (Equiv.refl O) '' Z = Z by simp, isFace_vf, isFace_vf] at this; exact this
  have ff : ∀ g : Fac (F j0), ∃ f : Basic E H → Dual ℝ (Eh D), RegF E H f ∧ ∀ y i, 0 ≤ f y (hom (F y) i) ∧ (f y (hom (F y) i) = 0 ↔ i ∈ g.1) := fun g => by
    have v := (isFace_vf _ _).1 g.2.1
    exact reg_facetD hD hF hr (fun y => (hs y _).1 v) fun y => (rk_eqB (hs y) h0 v).trans (rk_fac (hF j0) g)
  choose n nr hn using ff
  refine ⟨fun y => ∑ g : Fac (F j0), if Z ⊆ g.1 then n g y else 0, fun w w1 w2 => ?_, fun y i => ?_⟩
  · simp only [LinearMap.sum_apply]
    refine Reg.sum _ fun g => ?_
    split_ifs; exacts [nr g w w1 w2, Reg.zero]
  · have t : ∀ g ∈ (Finset.univ : Finset (Fac (F j0))), 0 ≤ (if Z ⊆ g.1 then n g y else 0) (hom (F y) i) := fun g _ => by split_ifs; exacts [(hn g y i).1, le_rfl]
    simp only [LinearMap.sum_apply]
    refine ⟨Finset.sum_nonneg t, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg t]
    refine ⟨fun h => ?_, fun h g _ => ?_⟩
    · by_contra q
      obtain ⟨g, g1, g2⟩ := fac_sep (F j0) Z (hZ j0) i q
      have := h g (Finset.mem_univ g)
      rw [ite_eq_left g1] at this
      exact g2 ((hn g y i).2.1 this)
    · split_ifs with q
      exacts [(hn g y i).2.2 (q h), rfl]
end

end PT4.Fac

namespace PT4.Fac
open PT4.Dm PT4.Dma.C1 PT4.Noc PT4.Fdm
open PT4.Fp (Reg)
open PT4.Fa (Reg.one Reg.zero)
open PT4.GConv (Vf isFace_vf)
open PT4Fin (Eh hom)

variable {D : ℕ}

/-- the position of two lists: l1 = 0 on the second list, l2 = 0 on the first one, and each form is positive on the other list -/
structure Pos2 {V V' : Type} (g : V → EV (D + 2)) (g' : V' → EV (D + 2)) (l1 l2 : EV (D + 2)) : Prop where
  a1 : ∀ v, 0 < l1 ⬝ᵥ g v
  a2 : ∀ v, l2 ⬝ᵥ g v = 0
  b1 : ∀ v, l1 ⬝ᵥ g' v = 0
  b2 : ∀ v, 0 < l2 ⬝ᵥ g' v

/-- fill up with zeros -/
def pad (v : Fin 5 → ℝ) : EV (D + 2) := fun j => if h : j.1 < 5 then v ⟨j.1, h⟩ else 0

/-- the triangle u1, u2, u3 -/
def g6 : Fin 3 → Fin 5 → ℝ := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]]
/-- the tetrahedron -/
def h6 (t : ℝ) : Fin 4 → Fin 5 → ℝ := ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![1, 1, -2, 1, t], ![1, -2, 1, t, 2 * t ^ 2]]

/-- the inequality t^2 > 0 -/
noncomputable abbrev H6 : Finset (MvPolynomial Unit ℚ) := {MvPolynomial.X () ^ 2}
/-- S = {t : t^2 > 0} -/
noncomputable abbrev S6 : Set (Unit → ℝ) := Basic (∅ : Finset (MvPolynomial Unit ℚ)) H6

theorem s6_iff {y : Unit → ℝ} : y ∈ S6 ↔ y () ≠ 0 := by
  constructor
  · rintro ⟨-, h⟩ q
    have := h _ (Finset.mem_singleton_self _)
    simp [ev, q] at this
  · intro h
    refine ⟨by simp, fun f hf => ?_⟩
    rw [Finset.mem_singleton.1 hf]
    have : ev y (MvPolynomial.X () ^ 2) = y () ^ 2 := by simp [ev]
    rw [this]; positivity

noncomputable def pt6 (t : ℝ) (h : t ≠ 0) : S6 := ⟨fun _ => t, s6_iff.2 h⟩
theorem s6_ne (y : S6) : y.1 () ≠ 0 := s6_iff.1 y.2

theorem pad_lt (v : Fin 5 → ℝ) (hD : 3 ≤ D) (j : Fin 5) : pad (D := D) v ⟨j.1, by omega⟩ = v j := dite_eq_left j.2

theorem pad_reg {s : Type} {E H : Finset (MvPolynomial s ℚ)} {v : Basic E H → Fin 5 → ℝ} (h : ∀ j, Reg E H fun y => v y j) (j) : Reg E H fun y => pad (D := D) (v y) j := by
  by_cases q : j.1 < 5
  · simp only [pad, dite_eq_left q]; exact h _
  · simp only [pad, dite_eq_right q]; exact Reg.zero

theorem pad_sum {n : ℕ} (v : Fin n → Fin 5 → ℝ) (c : Fin n → ℝ) : ∑ i, c i • pad (D := D) (v i) = pad (∑ i, c i • v i) := by
  funext j
  by_cases q : j.1 < 5
  · simp [pad, q, Finset.sum_apply]
  · simp [pad, q, Finset.sum_apply]

theorem pad_li (hD : 3 ≤ D) {n : ℕ} {v : Fin n → Fin 5 → ℝ} (h : LinearIndependent ℝ v) : LinearIndependent ℝ fun i => pad (D := D) (v i) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 h c ?_
  rw [pad_sum] at hc
  funext j
  have := congrFun hc ⟨j.1, by omega⟩
  rwa [pad_lt _ hD] at this

theorem pad_dot (hD : 3 ≤ D) (v w : Fin 5 → ℝ) : pad (D := D) v ⬝ᵥ pad w = v ⬝ᵥ w := by
  refine (Fintype.sum_of_injective (fun j : Fin 5 => (⟨j.1, by omega⟩ : Fin (D + 2))) (fun i j h => Fin.ext (Fin.mk.inj_iff.1 h)) _ _ (fun j hj => ?_) fun j => ?_).symm
  · have : ¬ j.1 < 5 := fun q => hj ⟨⟨j.1, q⟩, rfl⟩
    simp [pad, this]
  · rw [pad_lt _ hD, pad_lt _ hD]

/-! ## The hypotheses -/

theorem g6_li : LinearIndependent ℝ g6 := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp [g6, Fin.sum_univ_three] at h0 h1 h2
  intro i; fin_cases i <;> assumption

theorem h6_li (t : ℝ) : LinearIndependent ℝ (h6 t) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h3 := congrFun hc 3
  have h4 := congrFun hc 4
  simp [h6, Fin.sum_univ_four] at h0 h1 h3 h4
  have c3 : c 3 = 0 := by linarith
  have c2 : c 2 = 0 := by linarith
  rw [c2, c3] at h3 h4
  simp at h3 h4
  intro i; fin_cases i <;> assumption

/-- the two forms, for each value r of the first one with r > 0, r + t > 0, t (r + 2 t) > 0 -/
theorem h6_pos (hD : 3 ≤ D) {t r : ℝ} (r0 : 0 < r) (r1 : 0 < r + t) (r2 : 0 < t * (r + 2 * t)) : Pos2 (fun v => pad (D := D) (g6 v)) (fun v => pad (h6 t v)) (pad ![1, 1, 1, 0, 0]) (pad ![0, 0, 0, r, 1]) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩ <;> rw [pad_dot hD] <;> fin_cases v <;> simp [g6, h6, dotProduct, Fin.sum_univ_five]
  · norm_num
  · norm_num
  · exact r0
  · exact r1
  · linarith

theorem h6_pos' (hD : 3 ≤ D) {t : ℝ} (t0 : t ≠ 0) : ∃ l1 l2, Pos2 (fun v => pad (D := D) (g6 v)) (fun v => pad (h6 t v)) l1 l2 := by
  rcases lt_or_gt_of_ne t0 with h | h
  · exact ⟨_, _, h6_pos hD (r := -(3 / 2) * t) (by linarith) (by linarith) (by nlinarith)⟩
  · exact ⟨_, _, h6_pos hD (r := 1) one_pos (by linarith) (by nlinarith)⟩

theorem t_reg : Reg ∅ H6 fun y => y.1 () := PT4.Fp.Reg.coord ()

theorem q_reg {s : Type} {E H : Finset (MvPolynomial s ℚ)} (q : ℚ) {x : ℝ} (h : x = q) : Reg E H fun _ => x := by rw [h]; exact PT4.Fp.Reg.const q

theorem g6_reg {s : Type} {E H : Finset (MvPolynomial s ℚ)} (v j) : Reg E H fun _ => g6 v j := by
  fin_cases v <;> fin_cases j <;> first | exact Reg.zero | exact Reg.one

theorem h6_reg {s : Type} {E H : Finset (MvPolynomial s ℚ)} {t : Basic E H → ℝ} (ht : Reg E H t) (v j) : Reg E H fun y => h6 (t y) v j := by
  have a : Reg E H fun y => 2 * t y ^ 2 := by
    have := (q_reg (E := E) (H := H) 2 (x := 2) (by norm_num)).mul (ht.mul ht)
    simpa only [pow_two] using this
  have b : Reg E H fun _ => (-2 : ℝ) := q_reg (-2) (by norm_num)
  fin_cases v <;> fin_cases j <;> first | exact Reg.zero | exact Reg.one | exact b | exact ht | exact a

/-- THE HYPOTHESES HOLD -/
theorem six_hyp (hD : 3 ≤ D) : (S6).Nonempty ∧ (∀ v k, Reg ∅ H6 fun _ => pad (D := D) (g6 v) k) ∧ (∀ v k, Reg ∅ H6 fun y => pad (D := D) (h6 (y.1 ()) v) k) ∧
    FacA (D := D) 2 Set.univ (fun v => pad (g6 v)) ∧ (∀ y : S6, FacA (D := D) 3 Set.univ fun v => pad (h6 (y.1 ()) v)) ∧ ∀ y : S6, ∃ l1 l2, Pos2 (fun v => pad (D := D) (g6 v)) (fun v => pad (h6 (y.1 ()) v)) l1 l2 :=
  ⟨⟨_, (pt6 1 one_ne_zero).2⟩, fun v => pad_reg (g6_reg v), fun v => pad_reg (h6_reg t_reg v), facA_li (pad_li hD g6_li), fun _ => facA_li (pad_li hD (h6_li _)), fun y => h6_pos' hD (s6_ne y)⟩

/-! ## Not over S itself -/

/-- the coefficients of x3 in the basis -/
def cf6 (t : ℝ) : Fin 5 → ℝ := ![1, 1, -2, 1, t]

/-- **E6, NOT OVER S ITSELF** -/
theorem six_not (hD : 3 ≤ D) {U : Type} [Fintype U] {Q : S6 → U → Fin (D + 1) → ℝ} {e : Fin 3 → U} {e' : Fin 4 → U} (Qr : ∀ u k, Reg ∅ H6 fun y => Q y u k) (hP : ∀ y, PU6.IsPolytope (Q y))
    (hC : ∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) (M : ∀ y, PU6.IsFace (Q y) (Set.range e))
    (J : ∀ y : S6, ∃ (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (k : Fin 3 → ℝ) (k' : Fin 4 → ℝ), (∀ v, 0 < k v ∧ T (hom (Q y) (e v)) = k v • pad (g6 v)) ∧ ∀ v, 0 < k' v ∧ T (hom (Q y) (e' v)) = k' v • pad (h6 (y.1 ()) v)) : False := by
  have hne : (S6).Nonempty := ⟨_, (pt6 1 one_ne_zero).2⟩
  obtain ⟨lam, lr, hl⟩ := reg_face (by omega) hne hP hC Qr (Z := Set.range e) fun y => (isFace_vf _ _).1 (M y)
  choose T k k' hk hk' using J
  -- the values of the form
  have L0 : ∀ y v, lam y (hom (Q y) (e v)) = 0 := fun y v => (hl y _).2.2 ⟨v, rfl⟩
  have lin : ∀ y (z : Eh (D + 1)), lam y z = (lam y).comp (T y).symm.toLinearMap (T y z) := fun y z => by simp
  have L1 : ∀ y v, 0 < lam y (hom (Q y) (e' v)) := fun y v => by
    refine lt_of_le_of_ne (hl y _).1 fun q => ?_
    obtain ⟨u, hu⟩ := (hl y _).2.1 q.symm
    have a := (hk y u).2
    rw [hu, (hk' y v).2] at a
    obtain ⟨l1, l2, P⟩ := h6_pos' hD (s6_ne y)
    have := congrArg (l1 ⬝ᵥ ·) a
    simp only [dotProduct_smul, smul_eq_mul] at this
    rw [P.b1, mul_zero] at this
    exact (mul_pos (hk y u).1 (P.a1 u)).ne this
  -- the five vectors
  let idx : Fin 5 → U := ![e 0, e 1, e 2, e' 0, e' 1]
  let κ : S6 → Fin 5 → ℝ := fun y => ![k y 0, k y 1, k y 2, k' y 0, k' y 1]
  let W : S6 → Fin 5 → EV (D + 2) := fun y j => co (hom (Q y) (idx j))
  have κ0 : ∀ y j, 0 < κ y j := fun y j => by
    fin_cases j
    exacts [(hk y 0).1, (hk y 1).1, (hk y 2).1, (hk' y 0).1, (hk' y 1).1]
  have Tidx : ∀ y j, T y (hom (Q y) (idx j)) = κ y j • pad (Pi.single j 1) := fun y j => by
    fin_cases j
    · refine (hk y 0).2.trans (congrArg (fun z => k y 0 • pad z) ?_); funext m; fin_cases m <;> simp [g6]
    · refine (hk y 1).2.trans (congrArg (fun z => k y 1 • pad z) ?_); funext m; fin_cases m <;> simp [g6]
    · refine (hk y 2).2.trans (congrArg (fun z => k y 2 • pad z) ?_); funext m; fin_cases m <;> simp [g6]
    · refine (hk' y 0).2.trans (congrArg (fun z => k' y 0 • pad z) ?_); funext m; fin_cases m <;> simp [h6]
    · refine (hk' y 1).2.trans (congrArg (fun z => k' y 1 • pad z) ?_); funext m; fin_cases m <;> simp [h6]
  have Tsum : ∀ y (c : Fin 5 → ℝ), T y (∑ j, c j • hom (Q y) (idx j)) = pad fun j => c j * κ y j := fun y c => by
    have : ∀ j, T y (c j • hom (Q y) (idx j)) = (c j * κ y j) • pad (Pi.single j 1) := fun j => by rw [map_smul, Tidx, smul_smul]
    rw [map_sum, Finset.sum_congr rfl fun j _ => this j, pad_sum]
    refine congrArg pad (funext fun m => ?_)
    simp [Finset.sum_apply, Pi.single_apply]
  let coL : Eh (D + 1) →ₗ[ℝ] EV (D + 2) := { toFun := co, map_add' := fun a b => by funext j; refine Fin.cases rfl (fun _ => rfl) j, map_smul' := fun a b => by funext j; refine Fin.cases rfl (fun _ => rfl) j }
  have coi : Function.Injective coL := fun a b h => Prod.ext (congrFun h 0) (funext fun j => congrFun h j.succ)
  have Wli : ∀ y, LinearIndependent ℝ (W y) := fun y => by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    have h1 : coL (∑ j, c j • hom (Q y) (idx j)) = coL 0 := by rw [map_sum, map_zero, ← hc]; exact Finset.sum_congr rfl fun j _ => map_smul coL _ _
    have h2 := congrArg (T y) (coi h1)
    rw [Tsum, map_zero] at h2
    have := congrFun h2 ⟨j.1, by omega⟩
    rw [pad_lt _ hD] at this
    exact (mul_eq_zero.1 this).resolve_right (κ0 y j).ne'
  let c : S6 → Fin 5 → ℝ := fun y j => k' y 2 * cf6 (y.1 ()) j * (κ y j)⁻¹
  have rel : ∀ y, hom (Q y) (e' 2) = ∑ j, c y j • hom (Q y) (idx j) := fun y => by
    apply (T y).injective
    rw [Tsum, (hk' y 2).2]
    have : (fun j => c y j * κ y j) = k' y 2 • h6 (y.1 ()) 2 := by
      funext j
      show k' y 2 * cf6 (y.1 ()) j * (κ y j)⁻¹ * κ y j = _
      rw [inv_mul_cancel_right₀ (κ0 y j).ne']
      fin_cases j <;> rfl
    rw [this]; funext m; by_cases q : m.1 < 5 <;> simp [pad, q]
  have cr : ∀ j, Reg ∅ H6 fun y => c y j := reg_solve (W := W) (b := fun y => co (hom (Q y) (e' 2))) (fun j => co_reg (hom_reg Qr _).1 (hom_reg Qr _).2) (co_reg (hom_reg Qr _).1 (hom_reg Qr _).2) Wli fun y => by
    show coL _ = _
    rw [rel y, map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul coL _ _
  -- the quotient
  let A : S6 → ℝ := fun y => lam y (hom (Q y) (e' 0))
  let B : S6 → ℝ := fun y => lam y (hom (Q y) (e' 1))
  have Ar : Reg ∅ H6 A := lr _ (hom_reg Qr _).1 (hom_reg Qr _).2
  have Br : Reg ∅ H6 B := lr _ (hom_reg Qr _).1 (hom_reg Qr _).2
  have c3 : ∀ y, c y 3 = k' y 2 * 1 * (k' y 0)⁻¹ := fun y => rfl
  have c4 : ∀ y, c y 4 = k' y 2 * y.1 () * (k' y 1)⁻¹ := fun y => rfl
  have pk : ∀ y v, 0 < k' y v := fun y v => (hk' y v).1
  have den : ∀ y, B y * c y 4 ≠ 0 := fun y => mul_ne_zero (L1 y 1).ne' (by rw [c4]; exact mul_ne_zero (mul_ne_zero (pk y 2).ne' (s6_ne y)) (inv_ne_zero (pk y 1).ne'))
  obtain ⟨p, q, hpq⟩ := PT4.Fp.Reg.div (Ar.mul (cr 3)) (Br.mul (cr 4)) den
  -- the two inequalities
  let pp : S6 → ℝ := fun y => A y * (k' y 0)⁻¹
  let qq : S6 → ℝ := fun y => B y * (k' y 1)⁻¹
  have pp0 : ∀ y, 0 < pp y := fun y => mul_pos (L1 y 0) (inv_pos.2 (pk y 0))
  have qq0 : ∀ y, 0 < qq y := fun y => mul_pos (L1 y 1) (inv_pos.2 (pk y 1))
  have rho : ∀ y : S6, ev y.1 p / ev y.1 q = pp y / (y.1 () * qq y) := fun y => by
    refine (hpq y).2.symm.trans ?_
    show A y * c y 3 / (B y * c y 4) = _
    rw [c3, c4]
    have := (pk y 2).ne'; have := (pk y 1).ne'; have := (pk y 0).ne'; have := s6_ne y; have := (L1 y 1).ne'
    simp only [pp, qq]
    have : B y ≠ 0 := (L1 y 1).ne'
    field_simp
  -- values through T
  have val : ∀ y v, lam y (hom (Q y) (e' v)) * (k' y v)⁻¹ = (lam y).comp (T y).symm.toLinearMap (pad (h6 (y.1 ()) v)) := fun y v => by
    rw [lin y, (hk' y v).2, map_smul, smul_eq_mul, mul_comm (k' y v), mul_inv_cancel_right₀ (pk y v).ne']
  have valu : ∀ y v, (lam y).comp (T y).symm.toLinearMap (pad (g6 v)) = 0 := fun y v => by
    have := L0 y v
    rw [lin y, (hk y v).2, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (hk y v).1.ne'
  have I3 : ∀ y : S6, 0 < pp y + y.1 () * qq y := fun y => by
    have e : pad (D := D) (h6 (y.1 ()) 2) = pad (h6 (y.1 ()) 0) + y.1 () • pad (h6 (y.1 ()) 1) + pad (g6 0) + pad (g6 1) - (2 : ℝ) • pad (g6 2) := by
      funext m; by_cases q : m.1 < 5
      · simp only [pad, dite_eq_left q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        generalize (⟨m.1, q⟩ : Fin 5) = j
        fin_cases j <;> simp [h6, g6]
      · simp [pad, q]
    have a := mul_pos (L1 y 2) (inv_pos.2 (pk y 2))
    rw [val, e, map_sub, map_add, map_add, map_add, map_smul, map_smul, valu, valu, valu, ← val, ← val, smul_eq_mul] at a
    simpa [pp, qq, A, B] using a
  have I4 : ∀ y : S6, 0 < y.1 () * (pp y + 2 * (y.1 () * qq y)) := fun y => by
    have e : pad (D := D) (h6 (y.1 ()) 3) = y.1 () • pad (h6 (y.1 ()) 0) + (2 * y.1 () ^ 2) • pad (h6 (y.1 ()) 1) + pad (g6 0) - (2 : ℝ) • pad (g6 1) + pad (g6 2) := by
      funext m; by_cases q : m.1 < 5
      · simp only [pad, dite_eq_left q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        generalize (⟨m.1, q⟩ : Fin 5) = j
        fin_cases j <;> simp [h6, g6]
      · simp [pad, q]
    have a := mul_pos (L1 y 3) (inv_pos.2 (pk y 3))
    rw [val, e, map_add, map_sub, map_add, map_add, map_smul, map_smul, map_smul, valu, valu, valu, ← val, ← val, smul_eq_mul, smul_eq_mul] at a
    have a : 0 < y.1 () * pp y + 2 * y.1 () ^ 2 * qq y := by simpa [pp, qq, A, B] using a
    nlinarith
  refine no_quot p q (fun t ht => (hpq (pt6 t ht)).1) (fun t ht => ?_) fun t ht => ?_
  · have r := rho (pt6 t ht.ne)
    have i3 := I3 (pt6 t ht.ne); have i4 := I4 (pt6 t ht.ne); have q0 := qq0 (pt6 t ht.ne)
    change ev (fun _ => t) p / ev (fun _ => t) q = pp (pt6 t ht.ne) / (t * qq (pt6 t ht.ne)) at r
    change 0 < pp (pt6 t ht.ne) + t * qq (pt6 t ht.ne) at i3
    change 0 < t * (pp (pt6 t ht.ne) + 2 * (t * qq (pt6 t ht.ne))) at i4
    have n := mul_neg_of_neg_of_pos ht q0
    have i5 : pp (pt6 t ht.ne) + 2 * (t * qq (pt6 t ht.ne)) < 0 := by by_contra m; push Not at m; nlinarith
    rw [r]
    constructor
    · rw [lt_div_iff_of_neg n]; linarith
    · rw [div_lt_iff_of_neg n]; linarith
  · have r := rho (pt6 t ht.ne')
    change ev (fun _ => t) p / ev (fun _ => t) q = pp (pt6 t ht.ne') / (t * qq (pt6 t ht.ne')) at r
    rw [r]; exact div_pos (pp0 _) (mul_pos ht (qq0 _))

end PT4.Fac

namespace MarkedFacets.Marked.FacesEveryDimension

open MarkedFacets.Challenge (IsPolytope IsFace IsFacet IsCombIso IsProjIso Realization ShapeSpace classOf IsBasic IsRegularOn IsRegularMap IsBiregular SemialgebraicFunctions SemialgebraicHomotopies)
open MarkedFacets.Marked.EveryDimension (ArePositionForms IsVertexFlag scale facetMean centre transport)
open PT4.Fac (g6 h6 H6 S6 s6_iff s6_ne g6_li h6_li)
open PT4.Fp (Reg)

/-- The family `F` is realized without a model: as in `IsRealized`, with `S` itself in the place of `S'` and the identity in the place of `θ`. -/
def IsRealizedWithoutModel {ν J : Type} {V : J → Type} (d : ℕ) (a : J → ℕ) {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin (d + 1) → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin d → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
    (∀ j, IsFace P (Set.range (e j)) ∧ finrank ℝ (Submodule.span ℝ (Set.range fun v => ((1 : ℝ), P (e j v)))) = a j + 1) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (k : ∀ j, V j → ℝ),
      ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v

/-- The dimensions of the two marked faces: a triangle and a tetrahedron. -/
def dims (j : Fin 2) : ℕ := j.1 + 2

/-- The triangle `u_1, u_2, u_3` and the tetrahedron `x_1, x_2, x_3 = u_1 + u_2 - 2 u_3 + x_1 + t x_2, x_4 = u_1 - 2 u_2 + u_3 + t x_1 + 2 t^2 x_2` in the coordinates `(u_1, u_2, u_3, x_1, x_2)` of `ℝ^5`. -/
def triangleAndTetrahedron (t : ℝ) : ∀ j : Fin 2, Fin (dims j + 1) → Fin 5 → ℝ
  | 0 => (![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]] : Fin 3 → Fin 5 → ℝ)
  | 1 => (![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![1, 1, -2, 1, t], ![1, -2, 1, t, 2 * t ^ 2]] : Fin 4 → Fin 5 → ℝ)

/-- The parameter set `{t : t^2 > 0}`. -/
def nonzero : Set (Unit → ℝ) := {y | 0 < y () ^ 2}

lemma nonzero_eq : nonzero = S6 := by
  ext y; rw [s6_iff]; exact ⟨fun h q => by simp [nonzero, q] at h, fun h => by show 0 < y () ^ 2; positivity⟩

lemma li_both (t : ℝ) (j : Fin 2) : LinearIndependent ℝ (triangleAndTetrahedron t j) := by
  fin_cases j
  · exact g6_li
  · exact h6_li t

lemma lists_both (t : ℝ) (j : Fin 2) : IsFaceList (dims j) Set.univ (triangleAndTetrahedron t j) := faceList_iff.2 (PT4.Noc.facA_li (D := 3) (li_both t j))

lemma forms_both {t a : ℝ} (a0 : 0 < a) (a1 : 0 < a + t) (a2 : 0 < t * a + 2 * t ^ 2) : ArePositionForms (d := 4) (triangleAndTetrahedron t) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] := by
  constructor
  · intro j v
    fin_cases j
    · change Fin 3 at v; fin_cases v <;> simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five]
    · change Fin 4 at v; fin_cases v <;> simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five] <;> norm_num
  · intro i j ij v
    fin_cases i <;> fin_cases j
    · exact absurd rfl ij
    · change Fin 4 at v; fin_cases v <;> simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five] <;> first | assumption | linarith
    · change Fin 3 at v; fin_cases v <;> simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five]
    · exact absurd rfl ij

lemma reg_both {s : Type} {E H : Finset (MvPolynomial s ℚ)} {t : Basic E H → ℝ} (ht : Reg E H t) (j : Fin 2) (v : Fin (dims j + 1)) (i : Fin 5) : Reg E H fun y => triangleAndTetrahedron (t y) j v i := by
  fin_cases j
  · exact PT4.Fac.g6_reg (s := s) (E := E) (H := H) v i
  · exact PT4.Fac.h6_reg ht v i

lemma flag_id (n : ℕ) : IsVertexFlag (Set.univ : Set (Set (Fin n))) (id : Fin n → Fin n) := by
  refine ⟨fun i => {k | k ≤ i}, fun _ => trivial, fun i k h => ⟨fun x (hx : x ≤ i) => hx.trans h.le, fun q => absurd (q (le_refl k : k ≤ k)) (not_le.2 h)⟩, fun i hi => ?_, fun i => (le_refl i : i ≤ i), fun i k h q => ?_⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    show x.1 ≤ i.1; have := x.2; omega
  · have : k.1 ≤ i.1 := q
    omega

/-! ### Not without a model -/

lemma not_without_model' {S : Set (Unit → ℝ)} (hS : S = S6) : ¬ IsRealizedWithoutModel 4 dims fun (y : S) => triangleAndTetrahedron (y.1 ()) := by
  subst hS
  rintro ⟨U, fU, P, e, Θ, -, -, -, h4, ⟨-, W, h8, h9⟩, h10⟩
  have pd : ∀ v : Fin 5 → ℝ, PT4.Fac.pad (D := 3) v = v := fun v => funext fun j => dite_eq_left j.2
  refine PT4.Fac.six_not (D := 3) le_rfl (Q := fun y => (W y).1) (e := e 0) (e' := e 1) (fun u k => h9 u k) (fun y => (W y).2.1) (fun y y' => PT4.G.comb_trans (PT4.G.comb_symm (W y).2.2) (W y').2.2)
    (fun y => (PT4.Dw.comb_iff (W y).2.2 _).1 (h4 0).1) fun y => ?_
  obtain ⟨T, k, hT⟩ := h10 (W y)
  have hy : Θ (classOf (W y)) = y := by rw [h8]; exact Θ.apply_symm_apply y
  rw [hy] at hT
  exact ⟨T, k 0, k 1, fun v => ⟨(hT 0 v).1, by rw [pd]; exact (hT 0 v).2⟩, fun v => ⟨(hT 1 v).1, by rw [pd]; exact (hT 1 v).2⟩⟩

/-- The family is not realized without a model. -/
theorem not_without_model : ¬ IsRealizedWithoutModel 4 dims fun (y : nonzero) => triangleAndTetrahedron (y.1 ()) := not_without_model' nonzero_eq

/-! ### Realized, over a model -/

/-- The model `{(t, s) : s^2 = t^2, s > 0}` of the parameter set. -/
noncomputable abbrev modE : Finset (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2}
noncomputable abbrev modH : Finset (MvPolynomial (Fin 2) ℚ) := {MvPolynomial.X 1}

lemma mod_iff {z : Fin 2 → ℝ} : z ∈ Basic modE modH ↔ z 1 ^ 2 = z 0 ^ 2 ∧ 0 < z 1 := by
  simp [Basic, ev, sub_eq_zero]

lemma mod_ne (z : Basic modE modH) : z.1 0 ≠ 0 := fun q => by
  have h := mod_iff.1 z.2
  rw [q] at h
  have := pow_pos h.2 2
  rw [h.1] at this; simp at this

lemma mod_abs (z : Basic modE modH) : z.1 1 = |z.1 0| := by
  have h := mod_iff.1 z.2
  rw [← abs_of_pos h.2]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h.1

/-- The homeomorphism from the model onto the parameter set. -/
noncomputable def theta : Basic modE modH ≃ₜ nonzero where
  toFun z := ⟨fun _ => z.1 0, by have := mod_ne z; show 0 < z.1 0 ^ 2; positivity⟩
  invFun y := ⟨![y.1 (), |y.1 ()|], mod_iff.2 ⟨by simp, by
    have h : 0 < y.1 () ^ 2 := y.2
    have : y.1 () ≠ 0 := fun q => by simp [q] at h
    simpa using this⟩⟩
  left_inv z := Subtype.ext (by
    funext i; fin_cases i
    · rfl
    · exact (mod_abs z).symm)
  right_inv y := Subtype.ext (by funext i; rfl)
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun _ => (continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
    have c : Continuous fun y : nonzero => y.1 () := (continuous_apply ()).comp continuous_subtype_val
    fin_cases i
    · exact c
    · exact c.abs) _

/-- The coordinates of the frames in the basis below. -/
def Bm (c e x y : ℝ) : ∀ j : Fin 2, Matrix (Fin 4) (Fin (dims j + 1)) ℝ
  | 0 => (!![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 4) (Fin 3) ℝ)
  | 1 => (!![-1, 0, 0, 0; 0, 0, c, -2 * e; 0, 0, -2 * c, e; 0, 1, x, y] : Matrix (Fin 4) (Fin 4) ℝ)

lemma Bm_in {c e : ℝ} (hc : 0 < c) (he : 0 < e) (x y : ℝ) : InW (d := 4) (a := dims) (Bm c e x y) := by
  constructor
  · intro j
    refine Fintype.linearIndependent_iff.2 fun k hk => ?_
    fin_cases j
    · change Fin 3 → ℝ at k
      change ∑ n : Fin 3, k n • (fun i => (!![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 4) (Fin 3) ℝ) i n) = 0 at hk
      have h0 := congrFun hk 0; have h1 := congrFun hk 1; have h2 := congrFun hk 2
      simp [Fin.sum_univ_three] at h0 h1 h2
      intro i; change Fin 3 at i; fin_cases i <;> assumption
    · change Fin 4 → ℝ at k
      change ∑ n : Fin 4, k n • (fun i => (!![-1, 0, 0, 0; 0, 0, c, -2 * e; 0, 0, -2 * c, e; 0, 1, x, y] : Matrix (Fin 4) (Fin 4) ℝ) i n) = 0 at hk
      have h0 := congrFun hk 0; have h1 := congrFun hk 1; have h2 := congrFun hk 2; have h3 := congrFun hk 3
      simp [Fin.sum_univ_four] at h0 h1 h2 h3
      have a3 : k 3 * e = 0 := by linarith
      have k3 : k 3 = 0 := (mul_eq_zero.1 a3).resolve_right he.ne'
      have k2 : k 2 = 0 := (mul_eq_zero.1 (show k 2 * c = 0 by rw [k3] at h1; linarith)).resolve_right hc.ne'
      rw [k2, k3] at h3
      have k1 : k 1 = 0 := by linarith
      intro i; change Fin 4 at i; fin_cases i <;> assumption
  · intro i j ij t t0 h
    have h := congrFun h 0
    fin_cases i <;> fin_cases j
    · exact ij rfl
    · change (1 : ℝ) = t * -1 at h; linarith
    · change (-1 : ℝ) = t * 1 at h; linarith
    · exact ij rfl

/-- The basis of `ker σ`: `c_1 - p`, `u_2 - u_1`, `u_3 - u_1`, and the difference of the two scaled vectors `x_2` and `x_1`. -/
noncomputable def Rm (t A c e : ℝ) : Fin 4 → Fin 5 → ℝ :=
  ![![1 / 6 - (c + e) / 8, 1 / 6 - (c - 2 * e) / 8, 1 / 6 - (-2 * c + e) / 8, -(A + c + t * e) / 8, -(1 + t * c + 2 * t ^ 2 * e) / 8], ![-1, 1, 0, 0, 0], ![-1, 0, 1, 0, 0], ![0, 0, 0, -A, 1]]

lemma sigma_eq (a : ℝ) : ∑ i : Fin 2, (![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] : Fin 2 → Fin 5 → ℝ) i = ![1, 1, 1, a, 1] := by
  rw [Fin.sum_univ_two]; funext i; fin_cases i <;> simp

lemma sigma_R {t a A c e : ℝ} (ea : a * A = 1) (ec : (a + t) * c = 1) (ee : (t * a + 2 * t ^ 2) * e = 1) (k : Fin 4) : (![1, 1, 1, a, 1] : Fin 5 → ℝ) ⬝ᵥ Rm t A c e k = 0 := by
  fin_cases k
  · simp [Rm, dotProduct, Fin.sum_univ_five]; linear_combination (-1 / 8 : ℝ) * ea - 1 / 8 * ec - 1 / 8 * ee
  · simp [Rm, dotProduct, Fin.sum_univ_five]
  · simp [Rm, dotProduct, Fin.sum_univ_five]
  · simp [Rm, dotProduct, Fin.sum_univ_five]; linear_combination -ea

lemma frame_both {t a : ℝ} (a0 : 0 < a) (a1 : 0 < a + t) (a2 : 0 < t * a + 2 * t ^ 2) (j : Fin 2) (n : Fin (dims j + 1)) :
    frame (d := 4) (a := dims) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] (triangleAndTetrahedron t) (fun _ => id) j n =
      ∑ k, Bm (a + t)⁻¹ (t * a + 2 * t ^ 2)⁻¹ (t * (a + t)⁻¹) (2 * t ^ 2 * (t * a + 2 * t ^ 2)⁻¹) j k n • Rm t a⁻¹ (a + t)⁻¹ (t * a + 2 * t ^ 2)⁻¹ k := by
  have g0 : ∀ v : Fin 3, scale ![1, 1, 1, a, 1] (triangleAndTetrahedron t 0 v) = triangleAndTetrahedron t 0 v := fun v => by
    have : (![1, 1, 1, a, 1] : Fin 5 → ℝ) ⬝ᵥ triangleAndTetrahedron t 0 v = 1 := by fin_cases v <;> simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five]
    unfold scale; rw [this, inv_one, one_smul]
  have s0 : scale ![1, 1, 1, a, 1] (triangleAndTetrahedron t 1 (0 : Fin 4)) = a⁻¹ • ![0, 0, 0, 1, 0] := by
    have : (![1, 1, 1, a, 1] : Fin 5 → ℝ) ⬝ᵥ triangleAndTetrahedron t 1 (0 : Fin 4) = a := by simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five]
    unfold scale; rw [this]; rfl
  have s1 : scale ![1, 1, 1, a, 1] (triangleAndTetrahedron t 1 (1 : Fin 4)) = ![0, 0, 0, 0, 1] := by
    have : (![1, 1, 1, a, 1] : Fin 5 → ℝ) ⬝ᵥ triangleAndTetrahedron t 1 (1 : Fin 4) = 1 := by simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five]
    unfold scale; rw [this, inv_one, one_smul]; rfl
  have s2 : scale ![1, 1, 1, a, 1] (triangleAndTetrahedron t 1 (2 : Fin 4)) = (a + t)⁻¹ • ![1, 1, -2, 1, t] := by
    have : (![1, 1, 1, a, 1] : Fin 5 → ℝ) ⬝ᵥ triangleAndTetrahedron t 1 (2 : Fin 4) = a + t := by simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five]; ring
    unfold scale; rw [this]; rfl
  have s3 : scale ![1, 1, 1, a, 1] (triangleAndTetrahedron t 1 (3 : Fin 4)) = (t * a + 2 * t ^ 2)⁻¹ • ![1, -2, 1, t, 2 * t ^ 2] := by
    have : (![1, 1, 1, a, 1] : Fin 5 → ℝ) ⬝ᵥ triangleAndTetrahedron t 1 (3 : Fin 4) = t * a + 2 * t ^ 2 := by simp [triangleAndTetrahedron, dotProduct, Fin.sum_univ_five]; ring
    unfold scale; rw [this]; rfl
  have m0 : facetMean (d := 4) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] (triangleAndTetrahedron t) 0 = ![1 / 3, 1 / 3, 1 / 3, 0, 0] := by
    unfold facetMean
    rw [sigma_eq]
    change (Fintype.card (Fin 3) : ℝ)⁻¹ • ∑ v : Fin 3, scale _ (triangleAndTetrahedron t 0 v) = _
    rw [Fin.sum_univ_three, g0, g0, g0]
    funext i; fin_cases i <;> simp [triangleAndTetrahedron]
  have m1 : facetMean (d := 4) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] (triangleAndTetrahedron t) 1 =
      (4 : ℝ)⁻¹ • (a⁻¹ • ![0, 0, 0, 1, 0] + ![0, 0, 0, 0, 1] + (a + t)⁻¹ • ![1, 1, -2, 1, t] + (t * a + 2 * t ^ 2)⁻¹ • ![1, -2, 1, t, 2 * t ^ 2]) := by
    unfold facetMean
    rw [sigma_eq]
    change (Fintype.card (Fin 4) : ℝ)⁻¹ • ∑ v : Fin 4, scale _ (triangleAndTetrahedron t 1 v) = _
    rw [Fin.sum_univ_four, s0, s1, s2, s3, Fintype.card_fin]; norm_num
  have ce : centre (d := 4) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] (triangleAndTetrahedron t) = (2 : ℝ)⁻¹ • (![1 / 3, 1 / 3, 1 / 3, 0, 0] +
      (4 : ℝ)⁻¹ • (a⁻¹ • ![0, 0, 0, 1, 0] + ![0, 0, 0, 0, 1] + (a + t)⁻¹ • ![1, 1, -2, 1, t] + (t * a + 2 * t ^ 2)⁻¹ • ![1, -2, 1, t, 2 * t ^ 2])) := by
    unfold centre
    rw [Fin.sum_univ_two, m0, m1, Fintype.card_fin]; norm_num
  have ha := a0.ne'; have hb := a1.ne'; have hq := a2.ne'
  have ex : ∀ (j : Fin 2) (n : Fin (dims j + 1)) , n ≠ 0 → frame (d := 4) (a := dims) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] (triangleAndTetrahedron t) (fun _ => id) j n =
      scale ![1, 1, 1, a, 1] (triangleAndTetrahedron t j n) - scale ![1, 1, 1, a, 1] (triangleAndTetrahedron t j 0) := fun j n h => by
    unfold frame; rw [ite_eq_right h, sigma_eq]; rfl
  have ez : ∀ j : Fin 2, frame (d := 4) (a := dims) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] (triangleAndTetrahedron t) (fun _ => id) j 0 =
      facetMean (d := 4) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] (triangleAndTetrahedron t) j - centre (d := 4) ![![0, 0, 0, a, 1], ![1, 1, 1, 0, 0]] (triangleAndTetrahedron t) := fun j => by
    unfold frame; rw [ite_eq_left rfl]
  rw [Fin.sum_univ_four]
  set b := (a + t)⁻¹ with hb'
  set r := (t * a + 2 * t ^ 2)⁻¹ with hr'
  have eb : b * a + b * t = 1 := by rw [hb', ← mul_add]; exact inv_mul_cancel₀ hb
  have er : r * (t * a) + r * (2 * t ^ 2) = 1 := by rw [hr', ← mul_add]; exact inv_mul_cancel₀ hq
  have ea : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have k2 : b - a⁻¹ = -(t * b * a⁻¹) := by linear_combination a⁻¹ * eb - b * ea
  have k3 : r * t - a⁻¹ = -(2 * t ^ 2 * r * a⁻¹) := by linear_combination a⁻¹ * er - r * t * ea
  fin_cases j
  · change Fin 3 at n
    fin_cases n
    · refine (ez 0).trans ?_
      rw [m0, ce]
      funext i; fin_cases i <;> simp [Bm, Rm] <;> ring
    · refine (ex 0 (1 : Fin 3) (show (1 : Fin 3) ≠ 0 by decide)).trans ?_
      refine (congrArg₂ (· - ·) (g0 1) (g0 0)).trans ?_
      funext i; fin_cases i <;> simp [Bm, Rm, triangleAndTetrahedron]
    · refine (ex 0 (2 : Fin 3) (show (2 : Fin 3) ≠ 0 by decide)).trans ?_
      refine (congrArg₂ (· - ·) (g0 2) (g0 0)).trans ?_
      funext i; fin_cases i <;> simp [Bm, Rm, triangleAndTetrahedron]
  · change Fin 4 at n
    fin_cases n
    · refine (ez 1).trans ?_
      rw [m1, ce]
      funext i; fin_cases i <;> simp [Bm, Rm] <;> ring
    · refine (ex 1 (1 : Fin 4) (show (1 : Fin 4) ≠ 0 by decide)).trans ?_
      refine (congrArg₂ (· - ·) s1 s0).trans ?_
      funext i; fin_cases i <;> simp [Bm, Rm]
    · refine (ex 1 (2 : Fin 4) (show (2 : Fin 4) ≠ 0 by decide)).trans ?_
      refine (congrArg₂ (· - ·) s2 s0).trans ?_
      funext i; fin_cases i <;> simp [Bm, Rm] <;> first | ring1 | linear_combination k2
    · refine (ex 1 (3 : Fin 4) (show (3 : Fin 4) ≠ 0 by decide)).trans ?_
      refine (congrArg₂ (· - ·) s3 s0).trans ?_
      funext i; fin_cases i <;> simp [Bm, Rm] <;> first | ring1 | linear_combination k3

/-! ### The example -/

lemma Bm_mem {X : Type} {G : Set (X → ℝ)} (hG : PT4.Jc.FunCls G) {c e x y : X → ℝ} (hc : c ∈ G) (he : e ∈ G) (hx : x ∈ G) (hy : y ∈ G) (j : Fin 2) (i : Fin 4) (n : Fin (dims j + 1)) :
    (fun z => Bm (c z) (e z) (x z) (y z) j i n) ∈ G := by
  have k0 : (fun _ : X => (0 : ℝ)) ∈ G := hG.con _ isAlgebraic_zero
  have k1 : (fun _ : X => (1 : ℝ)) ∈ G := hG.con _ isAlgebraic_one
  have k2 : (fun _ : X => (-1 : ℝ)) ∈ G := hG.con _ isAlgebraic_one.neg
  have k3 : (fun _ : X => (-2 : ℝ)) ∈ G := hG.con _ (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (-2))
  have k4 := hG.mul _ k3 _ hc
  have k5 := hG.mul _ k3 _ he
  fin_cases j
  · change Fin 3 at n
    fin_cases i <;> fin_cases n <;> first | exact k0 | exact k1
  · change Fin 4 at n
    fin_cases i <;> fin_cases n <;> first | exact k0 | exact k1 | exact k2 | exact hc | exact he | exact hx | exact hy | exact k4 | exact k5

/-- The number `a = 3 |t| / 2` gives position forms: `a`, `a + t` and `t a + 2 t^2` are positive. -/
lemma pos_a {t a : ℝ} (t0 : t ≠ 0) (h : a = 3 / 2 * |t|) : 0 < a ∧ 0 < a + t ∧ 0 < t * a + 2 * t ^ 2 := by
  rw [h]
  rcases lt_or_gt_of_ne t0 with q | q
  · rw [abs_of_neg q]; exact ⟨by linarith, by linarith, by nlinarith⟩
  · rw [abs_of_pos q]; exact ⟨by linarith, by linarith, by positivity⟩

lemma system_both {t : ℝ} (t0 : t ≠ 0) : IsSystemOfFaces 4 dims (fun _ => Set.univ) (triangleAndTetrahedron t) :=
  ⟨lists_both t, _, forms_both (pos_a t0 rfl).1 (pos_a t0 rfl).2.1 (pos_a t0 rfl).2.2⟩

/-- Over the model `S' = {(t,s) : s^2 = t^2, s > 0}` the family is contractible, with one constant for all points of `S'`, that is, the same constant on both components of `S'`. This is the pull-back of the printed family from `S = {t : t^2 > 0}`; the statement over `S` itself is not claimed. -/
theorem contractible_both : IsContractible 4 dims (fun _ => Set.univ) fun z : Basic modE modH => triangleAndTetrahedron (z.1 0) := by
  let t : Basic modE modH → ℝ := fun z => z.1 0
  let a : Basic modE modH → ℝ := fun z => 3 / 2 * z.1 1
  let q : Basic modE modH → ℝ := fun z => t z * a z + 2 * t z ^ 2
  have pos : ∀ z, 0 < a z ∧ 0 < a z + t z ∧ 0 < q z := fun z => pos_a (mod_ne z) (by show _ = _; rw [← mod_abs z])
  have co : ∀ (r : ℚ) {x : ℝ}, x = r → Reg modE modH fun _ => x := fun r x h => by rw [h]; exact Reg.const r
  have tr : Reg modE modH t := Reg.coord 0
  have ar : Reg modE modH a := (co (3 / 2) (by norm_num)).mul (Reg.coord 1)
  have t2 : Reg modE modH fun z => 2 * t z ^ 2 := by
    have := (co 2 (x := 2) (by norm_num)).mul (tr.mul tr)
    simpa only [pow_two] using this
  have ia : Reg modE modH fun z => (a z)⁻¹ := PT4.Fa.Reg.inv ar fun z => (pos z).1.ne'
  have ic : Reg modE modH fun z => (a z + t z)⁻¹ := PT4.Fa.Reg.inv (ar.add tr) fun z => (pos z).2.1.ne'
  have ie : Reg modE modH fun z => (q z)⁻¹ := PT4.Fa.Reg.inv ((tr.mul ar).add t2) fun z => (pos z).2.2.ne'
  have F1 : ∀ {f : Basic modE modH → ℝ}, Reg modE modH f → f ∈ SemialgebraicFunctions (Basic modE modH) := fun {f} h => by
    show f ∈ PT4.Jf.CsF _
    rw [PT4.Jf.csF_eq (PT4.Jc.basic_dn _ _)]; exact PT4.Jc.expl_cd (.reg h)
  have hG := PT4.Jc.cdt_cls (Basic modE modH)
  have G1 : ∀ {f : Basic modE modH → ℝ}, Reg modE modH f → (fun x : unitInterval × Basic modE modH => f x.2) ∈ PT4.Jc.CDT (Basic modE modH) := fun h => PT4.Jc.cdt_snd (PT4.Jc.expl_cd (.reg h))
  have gt : (fun x : unitInterval × Basic modE modH => (x.1 : ℝ)) ∈ PT4.Jc.CDT (Basic modE modH) := ⟨continuous_subtype_val.comp continuous_fst, fun x => x (.inr ()), PT4.Jc.DF.crd _, fun _ => rfl⟩
  have gs : (fun x : unitInterval × Basic modE modH => 1 - (x.1 : ℝ)) ∈ PT4.Jc.CDT (Basic modE modH) := by
    have := hG.add _ (hG.con 1 isAlgebraic_one) _ (hG.mul _ (hG.con (-1) isAlgebraic_one.neg) _ gt)
    convert this using 2; ring
  let H : ∀ j, unitInterval × Basic modE modH → Matrix (Fin 4) (Fin (dims j + 1)) ℝ := fun j x =>
    Bm (1 - (x.1 : ℝ) + x.1 * (a x.2 + t x.2)⁻¹) (1 - (x.1 : ℝ) + x.1 * (q x.2)⁻¹) (x.1 * (t x.2 * (a x.2 + t x.2)⁻¹)) (x.1 * (2 * t x.2 ^ 2 * (q x.2)⁻¹)) j
  refine ⟨fun j z => ![![0, 0, 0, a z, 1], ![1, 1, 1, 0, 0]] j, fun j => id, fun z => Rm (t z) (a z)⁻¹ (a z + t z)⁻¹ (q z)⁻¹, fun j z => Bm (a z + t z)⁻¹ (q z)⁻¹ (t z * (a z + t z)⁻¹) (2 * t z ^ 2 * (q z)⁻¹) j,
    fun j => Bm 1 1 0 0 j, H, fun j i => ?_, fun z => forms_both (pos z).1 (pos z).2.1 (pos z).2.2, fun j => flag_id _, fun k i => ?_, fun z => ?_, fun z k => ?_, fun z j n => ?_, fun j x n => ?_, fun x => ?_, fun j z => ?_, fun j z => ?_⟩
  · refine F1 ?_
    fin_cases j <;> fin_cases i <;> first | exact PT4.Fa.Reg.zero | exact PT4.Fa.Reg.one | exact ar
  · refine F1 ?_
    have c0 : Reg modE modH fun _ => (1 / 6 : ℝ) := co (1 / 6) (by norm_num)
    have c1 : Reg modE modH fun _ => (1 / 8 : ℝ) := co (1 / 8) (by norm_num)
    have c2 : Reg modE modH fun _ => (2 : ℝ) := co 2 (by norm_num)
    fin_cases k <;> fin_cases i <;> first
      | exact PT4.Fa.Reg.zero | exact PT4.Fa.Reg.one | exact PT4.Fa.Reg.one.neg | exact ia.neg
      | (have := c0.sub ((ic.add ie).mul c1); convert this using 2; simp [Rm]; ring1)
      | (have := c0.sub ((ic.sub (c2.mul ie)).mul c1); convert this using 2; simp [Rm]; ring1)
      | (have := c0.sub ((ie.sub (c2.mul ic)).mul c1); convert this using 2; simp [Rm]; ring1)
      | (have := (((ia.add ic).add (tr.mul ie)).mul c1).neg; convert this using 2; simp [Rm]; ring1)
      | (have := (((PT4.Fa.Reg.one.add (tr.mul ic)).add (t2.mul ie)).mul c1).neg; convert this using 2; simp [Rm]; ring1)
  · refine Fintype.linearIndependent_iff.2 fun k hk => ?_
    have h0 := congrFun hk 0; have h1 := congrFun hk 1; have h2 := congrFun hk 2; have h3 := congrFun hk 3; have h4 := congrFun hk 4
    simp [Fin.sum_univ_four, Rm] at h0 h1 h2 h3 h4
    have k0 : k 0 = 0 := by linarith
    have k1 : k 1 = 0 := by rw [k0] at h1; linarith
    have k2 : k 2 = 0 := by rw [k0] at h2; linarith
    have k3 : k 3 = 0 := by rw [k0] at h4; linarith
    intro i; fin_cases i <;> assumption
  · show (∑ j : Fin 2, (![![0, 0, 0, a z, 1], ![1, 1, 1, 0, 0]] : Fin 2 → Fin 5 → ℝ) j) ⬝ᵥ _ = 0
    rw [sigma_eq]
    exact sigma_R (mul_inv_cancel₀ (pos z).1.ne') (mul_inv_cancel₀ (pos z).2.1.ne') (mul_inv_cancel₀ (pos z).2.2.ne') k
  · have := frame_both (pos z).1 (pos z).2.1 (pos z).2.2 j n
    exact this
  · show _ ∈ PT4.Jf.CsG _
    rw [PT4.Jf.csG_eq (PT4.Jc.basic_dn _ _)]
    exact Bm_mem hG (hG.add _ gs _ (hG.mul _ gt _ (G1 ic))) (hG.add _ gs _ (hG.mul _ gt _ (G1 ie))) (hG.mul _ gt _ (G1 (tr.mul ic))) (hG.mul _ gt _ (G1 (t2.mul ie))) j x n
  · have s0 : (0 : ℝ) ≤ x.1 := x.1.2.1
    have s1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
    have key : ∀ r : ℝ, 0 < r → 0 < 1 - (x.1 : ℝ) + x.1 * r := fun r hr => by
      rcases s0.eq_or_lt with h | h
      · rw [← h]; norm_num
      · have := mul_pos h hr; linarith
    exact Bm_in (key _ (inv_pos.2 (pos x.2).2.1)) (key _ (inv_pos.2 (pos x.2).2.2)) _ _
  · show Bm _ _ _ _ j = _
    simp
  · show Bm _ _ _ _ j = _
    simp

lemma regular_both {S : Set (Unit → ℝ)} (hS : S = S6) : IsRegularFamilyOfFaces 4 dims (fun _ => Set.univ) fun y : S => triangleAndTetrahedron (y.1 ()) := by
  subst hS
  exact ⟨fun j v i => reg_both PT4.Fac.t_reg j v i, fun y => system_both (s6_ne y)⟩

/-- **A model can be necessary for marked faces of smaller dimension.** The set `S = {t : t^2 > 0}` is a non-empty basic set; the triangle and the tetrahedron are a regular family of systems of faces of 4-polytopes on
`S`; this family is realized; and it is not realized without a model, that is, not with a homeomorphism from the shape space of the polytope to `S` that is regular in both directions. -/
theorem model_needed : IsBasic nonzero ∧ nonzero.Nonempty ∧ IsRegularFamilyOfFaces 4 dims (fun _ => Set.univ) (fun y : nonzero => triangleAndTetrahedron (y.1 ())) ∧
    IsRealized 4 dims (fun y : nonzero => triangleAndTetrahedron (y.1 ())) ∧ ¬ IsRealizedWithoutModel 4 dims fun y : nonzero => triangleAndTetrahedron (y.1 ()) := by
  have b : IsBasic nonzero := ⟨∅, H6, nonzero_eq⟩
  have n : nonzero.Nonempty := ⟨fun _ => 1, by show (0 : ℝ) < 1 ^ 2; norm_num⟩
  have r := regular_both nonzero_eq
  refine ⟨b, n, r, (joint_faces_every_dimension 4 le_rfl b n (by simp) r).2 ⟨Fin 2, inferInstance, Basic modE modH, theta, fun z => triangleAndTetrahedron (z.1 0), ⟨modE, modH, rfl⟩, fun _ => Reg.coord 0, ?_, contractible_both, fun z => ?_⟩, not_without_model⟩
  · exact ⟨fun j v i => reg_both (Reg.coord 0) j v i, fun z => system_both (mod_ne z)⟩
  · exact ⟨LinearEquiv.refl _ _, fun _ _ => 1, fun j v => ⟨one_pos, by rw [one_smul]; rfl⟩⟩

end MarkedFacets.Marked.FacesEveryDimension
