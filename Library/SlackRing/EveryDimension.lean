/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.PyramidRing
public import Library.PrintedRing.TheoremJ
public import Library.AllDims.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem J for every d ≥ 4, and the example with the ideal (y^m)

=== SOURCE
Theorem J of the paper: "Let d ≥ 4, let I be an ideal of ℚ[y_1, .., y_n] whose set S of real zeros is not empty, and let N be a natural number. There are a d-polytope P with more than N vertices and an isomorphism of ℚ-algebras A_P ≅ B_I that induces a homeomorphism M(P) → S, regular in both directions." The example is the paragraph after it.

=== HAND PROOF
(1) d = 4 is `printed_ring` of `Library/PrintedRing/TheoremJ.lean`, the printed proof of Section A.10 with the facts (R1) and (R2): a 4-polytope with more than N vertices and, for each spanning forest, an isomorphism A_P ≅ B_I that takes points to points. (`Library/SlackRing/AllIdeals.lean` has a second proof of this case, by local rings at the real points.) By `ap_pyr` a pyramid has the same ring with the same points, and it has one vertex more. Induction on d gives each d ≥ 4 (`poly_allD`).
(2) An isomorphism that takes points to points gives the homeomorphism Θ from M(P) to S (`points_iso`). The coordinate y_j of Θ(c) is the value at c of the element φ⁻¹(y_j) of A_P. An element of A_P is a quotient of the classes of two polynomials, and the denominator has no zero on M(P) (`at_frac`). So Θ is regular. In the same way the entry of Θ⁻¹(y) at a place s is the value at y of φ(X_s), so Θ⁻¹ is regular.
(3) The classes of the realizations of P correspond to the normalized slack matrices by a homeomorphism that is regular in both directions (`classes_are_matrices`). Compose it with Θ (`theorem_J_shape`).
(4) The example. For d = 4 there is a projectively unique polytope with rational vertices and A_P ≅ ℚ[y]/(y^m) (`truncated_ring`). A pyramid over it is projectively unique, since the classes of a pyramid are the classes of its base (`pyrCls`), its apex is (0, .., 0, 1), so its vertices are rational, and its ring is the same. A projectively unique polytope has one class, so it has one normalized slack matrix (`one_matrix`). B_I ≅ ℚ[y]/(y^m) is `bi_pow`: a polynomial that is not 0 at the only real zero 0 is a unit modulo y^m.

=== STATEMENTS
**`theorem_J`**, **`theorem_J_shape`**, **`example_pow`**.
FIDELITY. `theorem_J`: for every d ≥ 4, n, ideal I of ℚ[y_1, .., y_n] with a real zero, and N there is a list v of points of ℝ^d that is a d-polytope, each vertex listed once, with more than N vertices, such that FOR EACH spanning forest T there are φ : AP v T ≅ BI I over ℚ and a homeomorphism Θ from M(P) = `NF v T` (the normalized slack matrices as a subset of ℝ^(V × facets)) to S with: φ(r) at Θ(c) equals r at c for every r; each coordinate of Θ and of Θ⁻¹ is ONE quotient of two polynomials over ℚ whose denominator has no zero on the set. The points p and q in the statement are the homomorphisms with the coordinates c and Θ(c); they exist and are unique. The paper fixes one forest; here every forest is allowed, and `forest_ex` says that one exists.
`theorem_J_shape` is the same with the space `Cls v` of the projective classes of the realizations, with the quotient topology, in the place of `NF v T`.
`example_pow`: for every d ≥ 4, m ≥ 1, N there is a projectively unique d-polytope with rational vertices and more than N vertices such that for each spanning forest there is exactly one normalized slack matrix and AP v T ≅ ℚ[y]/(y^m) ≅ BI (y^m) as ℚ-algebras.
NOT STATED. No bound on the number of vertices. `theorem_J` does not say that P has rational vertices. The last sentences of the example, on the slack ideal, are in `Library/SlackRing/SlackIdealNotRadical.lean`. The polytope of `example_pow` is the one of `truncated_ring`; the example with the polytope of `theorem_J`, as in the paper, is `example_printed` in `Library/PrintedRing/Example.lean`.
No cited theorem and no hypothesis beyond the statement.
Reader. A separate AI reader read the statements of `theorem_J`, `theorem_J_shape` and `example_pow` and their definitions without the proofs and compared them with the printed text: each of the three is faithful to the print. `theorem_J` and `theorem_J_shape` each give their own polytope P; no theorem says that it is the same one, and the print needs only one of the two.
-/

open Module MvPolynomial PT4.GConv PT4.LocSch
open PU6 (IsPolytope IsFace ProjectivelyUnique)
open PT4.G (pyr)

namespace PT4.SlackRing

/-- Theorem J for a finite list of equations, with the points: d - 4 pyramids -/
theorem poly_allD {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) {ys : Fin n → ℝ} (hys : ∀ k, evq ys (g k) = 0) (N : ℕ) {d : ℕ} (hd : 4 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ φ : AP v T ≃ₐ[ℚ] BI (Ideal.span (Set.range g)), PtIso φ := by
  induction d, hd using Nat.le_induction with
  | base => exact PT4.PrintedJ.printed_ring g (ys := ys) (fun k => by rw [← evq_real]; exact hys k) N
  | succ d _ ih =>
    obtain ⟨V, fV, v, h1, h2, h3⟩ := ih
    refine ⟨Option V, inferInstance, pyr v, ?_, PT4.G.poly_pyr h2, fun T hT => ?_⟩
    · rw [Fintype.card_option]; omega
    · obtain ⟨φ, hφ⟩ := ap_pyr hT
      obtain ⟨ψ, hψ⟩ := h3 _ (dF_span hT)
      exact ⟨φ.trans ψ, hφ.trans hψ⟩

/-- the value of an element of the localized ring is a quotient of two polynomials over ℚ in the coordinates of the point -/
theorem at_frac {σ : Type} (W : Ideal (MvPolynomial σ ℚ)) (S : Set ((MvPolynomial σ ℚ ⧸ W) →ₐ[ℚ] ℝ)) (r : At S) :
    ∃ a b : MvPolynomial σ ℚ, ∀ (p : (MvPolynomial σ ℚ ⧸ W) →ₐ[ℚ] ℝ) (hp : p ∈ S),
      aeval (fun i => p (Ideal.Quotient.mk W (X i))) b ≠ 0 ∧ atPt S p hp r = aeval (fun i => p (Ideal.Quotient.mk W (X i))) a / aeval (fun i => p (Ideal.Quotient.mk W (X i))) b := by
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (NoZero S) r
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (s : MvPolynomial σ ℚ ⧸ W)
  have val : ∀ (p : (MvPolynomial σ ℚ ⧸ W) →ₐ[ℚ] ℝ) (f), aeval (fun i => p (Ideal.Quotient.mk W (X i))) f = p (Ideal.Quotient.mk W f) := fun p f => by
    have : aeval (fun i => p (Ideal.Quotient.mk W (X i))) = p.comp (Ideal.Quotient.mkₐ ℚ W) := MvPolynomial.algHom_ext fun i => by simp
    rw [this]; rfl
  refine ⟨f, g, fun p hp => ?_⟩
  have h0 : p (Ideal.Quotient.mk W g) ≠ 0 := by rw [hg]; exact s.2 p hp
  rw [val, val]
  refine ⟨h0, (eq_div_iff h0).2 ?_⟩
  have k := congrArg (atPt S p hp) e
  rwa [map_mul, atPt_alg, atPt_alg, ← hg] at k

/-- **Theorem J.** Let d ≥ 4, let I be an ideal of ℚ[y_1, .., y_n] with a real zero, and let N be a natural number. There is a d-polytope P with more than N vertices such that, for each choice of the spanning forest T, A_P is isomorphic to B_I as a ℚ-algebra. The isomorphism φ induces a homeomorphism Θ from M(P) (the normalized slack matrices) to the set S of the real zeros of I: the value of φ(r) at Θ(c) is the value of r at c. Θ is regular in both directions: the coordinates of Θ(c) are quotients of polynomials over ℚ in the coordinates of c with denominators that have no zero on M(P), and conversely -/
theorem theorem_J {d : ℕ} (hd : 4 ≤ d) {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) (hI : ∃ y : Fin n → ℝ, ∀ f ∈ I, aeval y f = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ (φ : AP v T ≃ₐ[ℚ] BI I) (Θ : NF v T ≃ₜ {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0}),
        (∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
          (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ c).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r) ∧
        (∀ j, PT4.G.Reg (Subtype.val : NF v T → V × Fac v → ℝ) fun c => (Θ c).1 j) ∧
        ∀ s, PT4.G.Reg (Subtype.val : {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0} → Fin n → ℝ) fun y => (Θ.symm y).1 s := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  obtain ⟨y, hy⟩ := hI
  have hg : Set.range (fun k => ((s.equivFin.symm k : s) : MvPolynomial (Fin n) ℚ)) = (s : Set (MvPolynomial (Fin n) ℚ)) := by
    ext f
    constructor
    · rintro ⟨k, rfl⟩; exact (s.equivFin.symm k).2
    · intro hf; exact ⟨s.equivFin ⟨f, hf⟩, by simp⟩
  obtain ⟨V, fV, v, h1, h2, h3⟩ := poly_allD (fun k => ((s.equivFin.symm k : s) : MvPolynomial (Fin n) ℚ)) (ys := y)
    (fun k => by rw [evq_real]; exact hy _ (Submodule.subset_span (s.equivFin.symm k).2)) N hd
  rw [hg] at h3
  refine ⟨V, fV, v, h1, h2, fun T hT => ?_⟩
  obtain ⟨φ0, H0⟩ := h3 T hT
  obtain ⟨φ, Θ, H⟩ := points_iso φ0 H0
  -- the points of the two rings that belong to c
  have P : ∀ c : NF v T, ∃ p : CP v T →ₐ[ℚ] ℝ, ∃ _ : p ∈ MP v T, ∀ s, p (mk v T (X s)) = c.1 s := fun c => by
    obtain ⟨p, hp, h⟩ := nf_mp c.2
    exact ⟨p, hp, fun s => (h (X s)).trans (aeval_X _ _)⟩
  have Q : ∀ y : {y : Fin n → ℝ | ∀ f ∈ Ideal.span (s : Set (MvPolynomial (Fin n) ℚ)), aeval y f = 0},
      ∃ q : (MvPolynomial (Fin n) ℚ ⧸ Ideal.span (s : Set (MvPolynomial (Fin n) ℚ))) →ₐ[ℚ] ℝ, ∀ j, q (Ideal.Quotient.mk _ (X j)) = y.1 j := fun y =>
    ⟨Ideal.Quotient.liftₐ _ (aeval y.1) y.2, fun j => aeval_X y.1 j⟩
  refine ⟨φ, Θ, H, fun j => ?_, fun t => ?_⟩
  · obtain ⟨a, b, hab⟩ := at_frac (Ideal.span (slackEqs v T)) (MP v T) (φ.symm (algebraMap (MvPolynomial (Fin n) ℚ ⧸ Ideal.span (s : Set (MvPolynomial (Fin n) ℚ))) (BI (Ideal.span (s : Set (MvPolynomial (Fin n) ℚ)))) (Ideal.Quotient.mk _ (X j))))
    refine ⟨a, b, fun c => ?_⟩
    obtain ⟨p, hp, e⟩ := P c
    obtain ⟨q, e'⟩ := Q (Θ c)
    obtain ⟨k1, k2⟩ := hab p hp
    have e2 : (fun i => p (Ideal.Quotient.mk (Ideal.span (slackEqs v T)) (X i))) = c.1 := funext e
    rw [e2] at k1 k2
    refine ⟨k1, k2 ▸ ?_⟩
    rw [← H c p hp q e e', φ.apply_symm_apply, atPt_alg, e']
  · obtain ⟨a, b, hab⟩ := at_frac (Ideal.span (s : Set (MvPolynomial (Fin n) ℚ))) Set.univ (φ (algebraMap (CP v T) (AP v T) (mk v T (X t))))
    refine ⟨a, b, fun y => ?_⟩
    obtain ⟨p, hp, e⟩ := P (Θ.symm y)
    obtain ⟨q, e'⟩ := Q y
    obtain ⟨k1, k2⟩ := hab q (Set.mem_univ q)
    have e2 : (fun i => q (Ideal.Quotient.mk (Ideal.span (s : Set (MvPolynomial (Fin n) ℚ))) (X i))) = y.1 := funext e'
    rw [e2] at k1 k2
    refine ⟨k1, k2 ▸ ?_⟩
    rw [H (Θ.symm y) p hp q e (by rw [Θ.apply_symm_apply]; exact e'), atPt_alg, e]

/-- **Theorem J for the shape space.** The same with the space of the projective classes of the realizations of P in the place of the set of the normalized slack matrices. If w is a realization of P, c its normalized slack matrix, and p, q the points of the two rings with the coordinates c and Θ [w], then the value of φ(r) at q is the value of r at p. Θ is a homeomorphism, regular in both directions: Θ [w] is regular in the coordinates of w, and some choice of one realization in each class is regular on S -/
theorem theorem_J_shape {d : ℕ} (hd : 4 ≤ d) {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) (hI : ∃ y : Fin n → ℝ, ∀ f ∈ I, aeval y f = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ (φ : AP v T ≃ₐ[ℚ] BI I) (Θ : PT4.G.Cls v ≃ₜ {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0}),
        (∀ (w : PT4.G.Real v) (c : NF v T), IsSlack w.1 c.1 → ∀ (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
          (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ (PT4.G.cl w)).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r) ∧
        PT4.G.Biregular Θ.toEquiv := by
  obtain ⟨V, fV, v, h1, h2, h3⟩ := theorem_J hd I hI N
  refine ⟨V, fV, v, h1, h2, fun T hT => ?_⟩
  obtain ⟨φ, Θ, H, r1, r2⟩ := h3 T hT
  obtain ⟨Ω, k1, -, k3, k4, W, k5, k6⟩ := classes_are_matrices h2 hT
  let Ω' : PT4.G.Cls v ≃ₜ NF v T := ⟨Ω, k3.1, k3.2⟩
  refine ⟨φ, Ω'.trans Θ, fun w c hc p hp q e e' r => ?_, fun j => ?_, fun y => W (Θ.symm y), fun y => k5 _, fun x i => ?_⟩
  · refine H c p hp q e (fun j => ?_) r
    rw [← (k1 w c).2 hc]; exact e' j
  · exact PT4.G.Reg.comp' (m := fun w : PT4.G.Real v => Ω (PT4.G.cl w)) k4 (r1 j)
  · exact PT4.G.Reg.comp' (m := fun y => Θ.symm y) r2 (k6 x i)

/-! ## The example, the ideal (y^m) -/

/-- a pyramid over a projectively unique polytope is projectively unique -/
theorem pu_pyr {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) : ProjectivelyUnique (pyr v) := by
  have := Fintype.ofFinite V
  have h1 : Subsingleton (PT4.G.Cls v) := PT4.LocSco.cls_sub hu
  have h2 : Subsingleton (PT4.G.Cls (pyr v)) := (PT4.G.pyrCls hv).subsingleton
  refine PT4.Dim3.pu_of_refl _ fun w hw hc => ?_
  exact PT4.G.cl_eq.1 (Subsingleton.elim (PT4.G.cl (PT4.G.base (PT4.G.poly_pyr hv))) (PT4.G.cl ⟨w, hw, hc⟩))

/-- a projectively unique polytope has exactly one normalized slack matrix -/
theorem one_matrix {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v) {T : SimpleGraph (V ⊕ Fac v)} (hT : SpanForest T (graph v)) :
    ∃! M, M ∈ NF v T := by
  have := Fintype.ofFinite V
  have h1 : Subsingleton (PT4.G.Cls v) := PT4.LocSco.cls_sub hu
  obtain ⟨Θ, -⟩ := classes_are_matrices hv hT
  have h2 : Subsingleton (NF v T) := Θ.symm.subsingleton
  exact ⟨_, (Θ (PT4.G.cl (PT4.G.base hv))).2, fun M hM => congrArg Subtype.val (Subsingleton.elim (⟨M, hM⟩ : NF v T) (Θ _))⟩

/-- **The example after Theorem J, for each d ≥ 4.** For each m ≥ 1 and N there is a projectively unique d-polytope P with rational vertices and more than N vertices such that, for each spanning forest T, the equations have exactly one real solution with positive entries off the incidences, A_P is isomorphic to ℚ[y]/(y^m), and A_P is isomorphic to B_I for I = (y^m) -/
theorem example_pow {d : ℕ} (hd : 4 ≤ d) (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → (∃! M, M ∈ NF v T) ∧
        Nonempty (AP v T ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m})) ∧ Nonempty (AP v T ≃ₐ[ℚ] BI (Ideal.span {(X 0 : MvPolynomial (Fin 1) ℚ) ^ m})) := by
  have key : ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → Nonempty (AP v T ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m})) := by
    induction d, hd using Nat.le_induction with
    | base => exact truncated_ring m hm N
    | succ d _ ih =>
      obtain ⟨V, fV, v, h1, h2, h3, h4, h5⟩ := ih
      refine ⟨Option V, inferInstance, pyr v, ?_, PT4.G.poly_pyr h2, pu_pyr h2 h3, ?_, fun T hT => ?_⟩
      · rw [Fintype.card_option]; omega
      · rintro (_ | i) k
        · refine Fin.lastCases ⟨1, by simp [pyr]⟩ (fun k => ⟨0, by simp [pyr]⟩) k
        · refine Fin.lastCases ⟨0, by simp [pyr]⟩ (fun k => ?_) k
          obtain ⟨q, hq⟩ := h4 i k
          exact ⟨q, by simp [pyr, hq]⟩
      · obtain ⟨φ, -⟩ := ap_pyr hT
        obtain ⟨ψ⟩ := h5 _ (dF_span hT)
        exact ⟨φ.trans ψ⟩
  obtain ⟨V, fV, v, h1, h2, h3, h4, h5⟩ := key
  obtain ⟨e⟩ := bi_pow m hm
  exact ⟨V, fV, v, h1, h2, h3, h4, fun T hT => ⟨one_matrix h2 h3 hT, h5 T hT, (h5 T hT).map fun g => g.trans e.symm⟩⟩

/-- for m ≥ 2 the ring of the example has a nilpotent element that is not 0 -/
theorem trunc_nil {m : ℕ} (hm : 2 ≤ m) {R : Type} [CommRing R] [Algebra ℚ R] (e : R ≃ₐ[ℚ] (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m})) : ¬ IsReduced R := by
  intro h
  have h1 : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}) Polynomial.X) ^ m = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have h2 : e.symm (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}) Polynomial.X) = 0 :=
    pow_eq_zero_iff (by omega : m ≠ 0) |>.1 (by rw [← map_pow, h1, map_zero])
  have h3 := (map_eq_zero_iff e.symm e.symm.injective).1 h2
  have h4 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h3)
  have h5 := Polynomial.natDegree_le_of_dvd h4 Polynomial.X_ne_zero
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h5
  omega

end PT4.SlackRing
