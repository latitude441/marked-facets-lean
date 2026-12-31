/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.StepPolytope
public import Library.SlackRing.RingMaps
public import Library.SlackRing.IdealSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4: for each ideal I of ℚ[y_1, .., y_n] whose set S of real zeros is not empty "there are a d-polytope P with more than N vertices and an isomorphism of ℚ-algebras A_P ≅ B_I that induces a homeomorphism M(P) → S, regular in both directions". It answers Question 13.4 of version 1 of the paper.
The printed proof is Section A.10; its formal version is `theorem_J_four` in `Library/PrintedRing/TheoremJ.lean`, and `theorem_J` for every d ≥ 4 uses it. The proof here is a second one, by another route: the polytope is that of a step system of the paper on projectively unique polytopes, with other sizes than the base host of Appendix A, and the equations are followed in local rings at the real points (`Library/SlackRing/LocalGlobal.lean`).

=== HAND PROOF
Let I be the ideal of g_1, .., g_r in ℚ[y_1, .., y_n], with a real zero.
(1) New variables T and w_i = T y_i. Take F_k without constant term with F_k(T y, T) = T^D g_k(y) (`homog`), and the equation M(2 T² + Σ w_i²) = T with a large integer M. A real solution with T > 0 has T ≤ 1/(2M) and |w_i| ≤ 1/M.
(2) Write the equations as sums and products (`fs`). For M large all names have absolute value < 1/4000 at each real solution with T > 0 (`ex_bd`). So the step system E = `sp` has the bounds at all its real solutions, and all its real solutions have T > 0.
(3) B_E ≅ B_I by `ring_iso` with G_j = w_j / T: a solution over a test ring near a real solution has T a unit, and w/T is a zero of I. A zero y over a test ring gives T = 1/(M(2 + Σ y_j²)), w = T y and the solution. In B_E: 1/T = M(2 + Σ G_j²), so T and w_j = G_j T are in each subalgebra as in (c) of `ring_iso`, and all names are polynomials over ℚ in w and T (`zs_pol`).
(4) A_P ≅ B_E by `step_ring` for the polytope P of a real solution. (5) Both isomorphisms take points to points, so the composite gives the homeomorphism (`PtIso.homeo` of `Library/SlackRing/Points.lean`).

=== STATEMENTS
`ideal_step`, `nf_cd`, `zero_cd`, `points_iso`, `ideal_poly`, `ideal_ring`, **`question_all`**, `forest_ex`.
FIDELITY. `question_all`: for each n, each ideal I of ℚ[y_1, .., y_n] with a real zero, and each N there is a 4-polytope P with more than N vertices such that A_P ≅ B_I over ℚ for each spanning forest T. A_P = `AP v T`: ℚ[m(a,g)] modulo the zeros at the incidences, the ones on T and all minors of size 6,
with all elements inverted that have no zero on the positive real points M(P). B_I = `BI I`: ℚ[y]/I with all elements inverted that have no zero on the real zeros of I. If I has no real zero then B_I = 0, and A_P is never 0; so the hypothesis is needed. The isomorphism φ comes with a homeomorphism Θ : M(P) → S, S the real zeros of I, with φ(r)(Θ(c)) = r(c) for all r in A_P and c in M(P). M(P) is `NF v T` with the topology of ℝ^(V × facets).
So Θ is regular in both directions: the coordinates of Θ(c) are the values at c of the elements φ⁻¹(y_j), quotients of polynomials over ℚ with denominators without a zero on M(P), and conversely. The vertices of P are real; the statement does not say that they are rational. `forest_ex`: spanning forests exist.
This file has d = 4 only. Theorem J for every d ≥ 4 is `theorem_J` in `Library/SlackRing/EveryDimension.lean`; it starts from `printed_ring` in `Library/PrintedRing/TheoremJ.lean` and goes from d = 4 to each larger d by pyramids, as the paper does at the end of Section A.10.
-/

open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.LocSb PT4.LocShp PT4.GConv
set_option linter.unusedSectionVars false
namespace PT4.SlackRing

/-- (1), (2) THE EQUATIONS OF AN IDEAL AS EXPRESSIONS: the scaled homogeneous forms, with small names at all real solutions with T > 0 -/
theorem ideal_step {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) : ∃ (M : ℕ) (es : Fin (r + 1) → Ex (n + 1)), 0 < M ∧
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (y : Fin n → A) (T : A), ((M : A) * (2 + ∑ j, y j ^ 2)) * T = 1 → (∀ k, evq y (g k) = 0) → (fs es).Pt (Yo es (ho y T))) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (Y : FI es → A), (fs es).Pt Y → Y = Yo es (fun i => Y (.inl i)) ∧
      (M : A) * (2 * Y (.inl (Fin.last n)) ^ 2 + ∑ j : Fin n, Y (.inl j.castSucc) ^ 2) = Y (.inl (Fin.last n)) ∧
      ∀ (y : Fin n → A), IsUnit (Y (.inl (Fin.last n))) → (∀ j : Fin n, Y (.inl j.castSucc) = Y (.inl (Fin.last n)) * y j) → ∀ k, evq y (g k) = 0) ∧
    ∀ Y : FI es → ℝ, (fs es).Pt Y → 0 < Y (.inl (Fin.last n)) → ∀ s, |Y s| < 1 / 4000 := by
  choose D0 hD0 using fun k => homog (g k)
  choose F f0 fv using fun k => hD0 k (D0 k) le_rfl
  choose e he using fun k => toEx (F k)
  let Q0 : MvPolynomial (Fin (n + 1)) ℚ := C 2 * X (Fin.last n) ^ 2 + ∑ i : Fin n, X i.castSucc ^ 2
  obtain ⟨s0, hs0⟩ := toEx Q0
  have c0 : constantCoeff Q0 = 0 := by simp [Q0]
  have he' : ∀ k (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin (n + 1) → A), ev (e k) x = evq x (F k) := fun k A _ _ x => by
    have := he k A x
    rw [f0, map_zero, map_zero, zero_add] at this; exact this.symm
  have hs' : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin (n + 1) → A), ev s0 x = 2 * x (Fin.last n) ^ 2 + ∑ i : Fin n, x i.castSucc ^ 2 := fun A _ _ x => by
    have := hs0 A x
    rw [c0, map_zero, map_zero, zero_add] at this
    rw [← this]
    show evq x Q0 = _
    simp only [Q0, map_add, map_mul, map_pow, map_sum, evq_X, evq_C]
    rw [show ((2 : ℚ) : ℝ) = 2 from by norm_num, map_ofNat (algebraMap ℝ A) 2]
  obtain ⟨Cs, cs0, hCs⟩ := ex_bd s0
  choose Ce' ce0 hCe using fun k => ex_bd (e k)
  obtain ⟨M, hM⟩ := exists_nat_gt (5000 * (Cs + ∑ k, Ce' k + 1))
  have sC : 0 ≤ ∑ k, Ce' k := Finset.sum_nonneg fun k _ => ce0 k
  have hM5 : (5000 : ℝ) < M := by nlinarith
  have hM0 : (0 : ℝ) < M := by linarith
  let es : Fin (r + 1) → Ex (n + 1) := Fin.cons (.add (nsm M s0) (.neg (.var (Fin.last n)))) e
  have ev0 : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin (n + 1) → A), ev (es 0) x = (M : A) * (2 * x (Fin.last n) ^ 2 + ∑ i : Fin n, x i.castSucc ^ 2) - x (Fin.last n) := fun A _ _ x => by
    show ev (nsm M s0) x + -x (Fin.last n) = _
    rw [ev_nsm, hs', sub_eq_add_neg]
  have evs : ∀ k (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin (n + 1) → A), ev (es k.succ) x = evq x (F k) := fun k A _ _ x => he' k A x
  have pz : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (Y : FI es → A), (fs es).Pt Y → Y = Yo es (fun i => Y (.inl i)) ∧
      (M : A) * (2 * Y (.inl (Fin.last n)) ^ 2 + ∑ j : Fin n, Y (.inl j.castSucc) ^ 2) = Y (.inl (Fin.last n)) ∧ ∀ k, evq (fun i => Y (.inl i)) (F k) = 0 := fun A _ _ Y hY => by
    obtain ⟨h1, h2⟩ := (fs_iff es Y).1 hY
    refine ⟨funext ?_, sub_eq_zero.1 ((ev0 A _).symm.trans (h2 0)), fun k => (evs k A _).symm.trans (h2 k.succ)⟩
    rintro (i | ⟨j, t⟩)
    · rfl
    · exact h1 j t
  refine ⟨M, es, by exact_mod_cast hM0, fun A _ _ y T hT hy => ?_, fun A _ _ Y hY => ?_, fun Y hY hT => ?_⟩
  · refine (fs_iff es _).2 ⟨fun j t => rfl, fun j => ?_⟩
    show ev (es j) (ho y T) = 0
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [ev0, ho_last]
      simp only [ho_cast, mul_pow]
      rw [← Finset.mul_sum]
      linear_combination T * hT
    · rw [evs, fv, hy, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := pz A Y hY
    refine ⟨h1, h2, fun y hu hj k => ?_⟩
    have e1 : (fun i => Y (.inl i)) = ho y (Y (.inl (Fin.last n))) := funext fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [ho_last]
      · rw [ho_cast]; exact hj j
    have := h3 k
    rw [e1, fv] at this
    exact (hu.pow _).mul_right_eq_zero.1 this
  · obtain ⟨h1, h2, -⟩ := pz ℝ Y hY
    set T := Y (.inl (Fin.last n)) with hTd
    set B := ∑ j : Fin n, Y (.inl j.castSucc) ^ 2 with hS
    have s1 : 0 ≤ B := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hδ : (0 : ℝ) < 1 / M := by positivity
    have Mδ : (M : ℝ) * (1 / M) = 1 := by field_simp
    have hδ5 : (1 : ℝ) / M < 1 / 5000 := one_div_lt_one_div_of_lt (by norm_num) hM5
    have T1 : T ≤ 1 / M := by
      have : (M : ℝ) * (2 * T) * T ≤ 1 * T := by nlinarith [mul_nonneg hM0.le s1]
      have h3 := le_of_mul_le_mul_right this hT
      rw [le_div_iff₀ hM0]; nlinarith
    have hy : ∀ i, |Y (.inl i)| ≤ 1 / M := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [← hTd, abs_of_pos hT]; exact T1
      · have a1 : Y (.inl j.castSucc) ^ 2 ≤ B := Finset.single_le_sum (f := fun j : Fin n => Y (.inl j.castSucc) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
        have a2 : (M : ℝ) * B ≤ T := by nlinarith [mul_nonneg hM0.le (sq_nonneg T)]
        have a3 : B ≤ (1 / M) ^ 2 := by
          have : (M : ℝ) * B ≤ M * (1 / M) ^ 2 := by
            rw [pow_two, ← mul_assoc, Mδ, one_mul]; exact a2.trans T1
          exact le_of_mul_le_mul_left this hM0
        exact abs_le_of_sq_le_sq (a1.trans a3) hδ.le
    have sm : ∀ C', 0 ≤ C' → C' ≤ Cs + ∑ k, Ce' k → C' * (1 / M) ≤ 1 / 5000 := fun C' _ h => by
      rw [mul_one_div, div_le_div_iff₀ hM0 (by norm_num)]; nlinarith
    have b0 := hCs (1 / M) hδ.le (by linarith) (fun i => Y (.inl i)) hy
    rw [h1]
    rintro (i | ⟨j, t⟩)
    · exact lt_of_le_of_lt (hy i) (by linarith)
    · show |xt (es j) _ t| < _
      refine lt_of_le_of_lt (?_ : _ ≤ (1 : ℝ) / 5000) (by norm_num)
      revert t
      refine Fin.cases ?_ (fun k => ?_) j
      · have q1 : (M : ℝ) * |ev s0 fun i => Y (.inl i)| = T := by
          rw [hs', abs_of_nonneg (by positivity)]; exact h2
        have q2 : ev (nsm M s0) (fun i => Y (.inl i)) = T := by rw [ev_nsm, hs']; exact h2
        refine sm_add (1 / 5000) _ (sm_nsm _ _ (sm_mono b0.2 (sm Cs cs0 (by linarith))) M (by rw [q1]; linarith) (by norm_num)) (sm_neg _ _ (sm_var _ _ _) ?_) ?_
        · exact (hy (Fin.last n)).trans hδ5.le
        · rw [q2]; show |T + -T| ≤ _; rw [add_neg_cancel, abs_zero]; norm_num
      · exact sm_mono (hCe k (1 / M) hδ.le (by linarith) (fun i => Y (.inl i)) hy).2 (sm (Ce' k) (ce0 k) (by
          have := Finset.single_le_sum (f := Ce') (fun k _ => ce0 k) (Finset.mem_univ k); linarith))

/-- M(P) in coordinates is the set of the normalized slack matrices -/
theorem nf_cd {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} : NF v T = Cd (W := slackEqs v T) (MP v T) := by
  ext c
  constructor
  · intro hc
    obtain ⟨p, hp, h⟩ := nf_mp hc
    exact ⟨p, hp, fun i => (h (X i)).trans (aeval_X _ _)⟩
  · rintro ⟨p, hp, h⟩
    have := mp_nf hp
    rwa [show (fun q => p (mk v T (X q))) = c from funext h] at this

/-- the real points of the ring of an ideal in coordinates are the real zeros -/
theorem zero_cd {τ : Type} (W : Set (MvPolynomial τ ℚ)) : Cd (W := W) (Set.univ : Set (CW W →ₐ[ℚ] ℝ)) = {y : τ → ℝ | ∀ f ∈ Ideal.span W, aeval y f = 0} := by
  ext y
  constructor
  · rintro ⟨q, -, h⟩ f hf
    rw [← funext h, ← pt_val, mkW_zero.2 hf, map_zero]
  · intro hy
    exact ⟨Ideal.Quotient.liftₐ _ (aeval y) hy, Set.mem_univ _, fun i => aeval_X y i⟩

/-- (5) an isomorphism of A_P and the ring of an ideal that takes points to points, with its homeomorphism -/
theorem points_iso {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} {T : SimpleGraph (V ⊕ Fac v)} {n : ℕ} {W : Set (MvPolynomial (Fin n) ℚ)} (φ : AP v T ≃ₐ[ℚ] BI (Ideal.span W)) (H : PtIso φ) :
    ∃ (φ : AP v T ≃ₐ[ℚ] BI (Ideal.span W)) (Θ : NF v T ≃ₜ {y : Fin n → ℝ | ∀ f ∈ Ideal.span W, aeval y f = 0}),
      ∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ Ideal.span W) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
        (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ c).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r := by
  obtain ⟨Θ, hΘ⟩ := PtIso.homeo (W := slackEqs v T) (W' := W) H
  exact ⟨φ, (Homeomorph.setCongr nf_cd).trans (Θ.trans (Homeomorph.setCongr (zero_cd W))), fun c p hp q h1 h2 r => hΘ ⟨c.1, nf_cd (v := v) ▸ c.2⟩ p hp q (Set.mem_univ q) h1 h2 r⟩

/-- the vertex set of the layout is finite -/
theorem vv_fin {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (N : ℕ) : Finite (VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card) := inferInstance

/-- (3), (4) THE RING OF AN IDEAL GIVEN BY FINITELY MANY POLYNOMIALS WITH A REAL ZERO -/
theorem ideal_poly {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) {ys : Fin n → ℝ} (hys : ∀ k, evq ys (g k) = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ φ : AP v T ≃ₐ[ℚ] BI (Ideal.span (Set.range g)), PtIso φ := by
  classical
  obtain ⟨M, es, hM, h1, h2, h3⟩ := ideal_step g
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  let t : FI es := .inl (Fin.last n)
  let E := sp (fs es) t
  have hE : E.Ok := sp_ok _ _
  -- the inverse of M(2 + Σ y²)
  have inv : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (y : Fin n → A), ∃ T, ((M : A) * (2 + ∑ j, y j ^ 2)) * T = 1 ∧ 0 < L.π T := fun A _ _ L y => by
    have e : L.π ((M : A) * (2 + ∑ j, y j ^ 2)) = M * (2 + ∑ j, L.π (y j) ^ 2) := by
      simp only [map_mul, map_add, map_sum, map_pow, map_natCast, map_ofNat]
    have p : 0 < (M : ℝ) * (2 + ∑ j, L.π (y j) ^ 2) := mul_pos hM0 (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun j _ => sq_nonneg _))
    obtain ⟨T, hT⟩ := (L.unit (by rw [e]; exact p.ne')).exists_right_inv
    refine ⟨T, hT, ?_⟩
    have k := congrArg L.π hT
    rw [map_mul, map_one, e] at k
    exact (mul_pos_iff_of_pos_left p).1 (by rw [k]; exact one_pos)
  -- each solution over A comes from a solution of the family
  have sol : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (z : Nm (FI es) (FK es) (FP es) ⊕ Unit → A), (∀ f ∈ stepEqs E, evq z f = 0) → ∃ Y : FI es → A, (fs es).Pt Y ∧ z = zs (fs es) t Y := fun A _ _ z hz => by
    obtain ⟨a, b⟩ := (step_zero z).1 hz
    exact sp_of _ _ a b
  have back : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (Y : FI es → A), (fs es).Pt Y → ∀ f ∈ stepEqs E, evq (zs (fs es) t Y) f = 0 := fun A _ _ Y hY => (step_zero _).2 ⟨sp_ln _ _ hY, sp_sq _ _ Y⟩
  have hn : ∀ v, E.Sl v → E.Nr v := fun v hv => by
    obtain ⟨Y, hY, rfl⟩ := sp_of (fs es) t (A := ℝ) (z := v) (fun k => by simpa using hv.ln k) (fun d => by linear_combination 2 * hv.sq d)
    have p : 0 < Y t := (hv.bd (Sum.inr ())).1
    exact (sp_sl _ _ hY (h3 Y hY p) p).2
  -- the real point of a real zero
  have real : ∀ (y : Fin n → ℝ) (T : ℝ), ((M : ℝ) * (2 + ∑ j, y j ^ 2)) * T = 1 → 0 < T → (∀ k, evq y (g k) = 0) → E.Sl (zs (fs es) t (Yo es (ho y T))) := fun y T hT p hy => by
    have hY := h1 ℝ y T hT hy
    have p' : 0 < Yo es (ho y T) (.inl (Fin.last n)) := by show 0 < ho y T (Fin.last n); rw [ho_last]; exact p
    exact (sp_sl _ _ hY (h3 _ hY p') p').1
  obtain ⟨T0, hT0, pT0⟩ := inv ℝ locR ys
  have h0 := real ys T0 hT0 pT0 hys
  have hS : (SE E).Nonempty := by obtain ⟨x, hx, -⟩ := sl_se h0; exact ⟨x, hx⟩
  obtain ⟨hp, hiso⟩ := step_ring N hE hn h0
  have := vv_fin E N
  let fV := Fintype.ofFinite (VV (Qc' (Nm (FI es) (FK es) (FP es) ⊕ Unit) (Km (FI es) (FK es) (FP es) ⊕ Unit) (FI es ⊕ FP es) ⊕ (FI es ⊕ FP es)) (lay E N).N1 (lay E N).M1 (lay E N).S.card)
  -- the elements w_j and T of B_E
  let ω : Fin (n + 1) → BE E := fun k => algebraMap (CW (stepEqs E)) (BE E) (mkW (stepEqs E) (X (Sum.inl (ns (.inl (.inl k)) .m)) - C (1 / 6)))
  have hω : ∀ {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {x : CW (stepEqs E) →ₐ[ℚ] ℝ} {z : Nm (FI es) (FK es) (FP es) ⊕ Unit → A} {χ : BE E →+* A}, Sol x L z χ →
      ∀ {Y : FI es → A}, z = zs (fs es) t Y → ∀ k, χ (ω k) = Y (.inl k) := fun hs Y e k => by
    show _ = _
    rw [hs.val, map_sub, evq_X, evq_C, e]
    show (algebraMap ℝ _ (1 / 6) + Y (.inl k)) - _ = _
    push_cast; ring
  have ωu : IsUnit (ω (Fin.last n)) := at_unit hS fun x hx => by
    have hs := atpt_sol hx
    obtain ⟨Y, hY, e⟩ := sol ℝ _ hs.zero
    rw [hω hs e]
    have p := (hx (Sum.inr ())).1
    have : x (mkW (stepEqs E) (X (Sum.inr ()))) = Y t := congrFun e (Sum.inr ())
    rw [this] at p; exact p.ne'
  obtain ⟨τ, hτ⟩ := ωu.exists_right_inv
  let G : Fin n → BE E := fun j => ω j.castSucc * τ
  have hiso2 : ∃ φ : BI (Ideal.span (Set.range g)) ≃ₐ[ℚ] BE E, PtIso φ := by
    refine ring_iso hS G (fun x hx A _ _ L z χ hs => ?_) (fun y0 hy0 A _ _ L y ry hy => ?_) (fun P hP hPi => ?_)
    · rintro _ ⟨k, rfl⟩
      obtain ⟨Y, hY, e⟩ := sol A z hs.zero
      have w := hω hs e
      have k1 := congrArg χ hτ
      rw [map_mul, map_one, w] at k1
      refine (h2 A Y hY).2.2 _ (IsUnit.of_mul_eq_one _ k1) (fun j => ?_) k
      show _ = _ * χ (ω j.castSucc * τ)
      rw [map_mul, w]
      linear_combination -Y (.inl j.castSucc) * k1
    · obtain ⟨T, hT, pT⟩ := inv A L y
      obtain ⟨T1, hT1, pT1⟩ := inv ℝ locR y0
      have eT : L.π T = T1 := by
        have k := congrArg L.π hT
        simp only [map_mul, map_add, map_sum, map_pow, map_natCast, map_ofNat, map_one, ry] at k
        have ne : (M : ℝ) * (2 + ∑ j, y0 j ^ 2) ≠ 0 := left_ne_zero_of_mul (hT1 ▸ one_ne_zero)
        exact mul_left_cancel₀ ne (k.trans hT1.symm)
      have hz0 := real y0 T1 hT1 pT1 fun k => hy0 _ ⟨k, rfl⟩
      obtain ⟨x, hx, ex⟩ := sl_se hz0
      have hY := h1 A y T hT fun k => hy _ ⟨k, rfl⟩
      have rY : (fun s => L.π (Yo es (ho y T) s)) = Yo es (ho y0 T1) := by
        have r0 : (fun i => L.π (ho y T i)) = ho y0 T1 := funext fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [ho_last, ho_last, eT]
          · rw [ho_cast, ho_cast, map_mul, eT, ry]
        funext s
        rcases s with i | ⟨j, s⟩
        · exact congrFun r0 i
        · show L.π (xt (es j) (ho y T) s) = xt (es j) (ho y0 T1) s
          rw [← xt_map L.π, r0]
      refine ⟨x, hx, zs (fs es) t (Yo es (ho y T)), fun i => ?_, back A _ hY, fun χ hs j => ?_⟩
      · rw [← zs_map (fs es) t L.π, rY, ← ex]; rfl
      · have w := hω hs rfl
        have k1 := congrArg χ hτ
        rw [map_mul, map_one, w] at k1
        show χ (ω j.castSucc * τ) = _
        rw [map_mul, w]
        have a1 : Yo es (ho y T) (.inl (Fin.last n)) = T := ho_last y T
        have a2 : Yo es (ho y T) (.inl j.castSucc) = T * y j := ho_cast y T j
        rw [a1] at k1
        rw [a2]
        linear_combination y j * k1
    · -- the inverse of T, then T, then w_j, then all names
      have e1 : τ = (M : BE E) * (2 + ∑ j, G j ^ 2) := local_eq fun x hx A _ _ L z r0 r1 χ hχ => by
        have hs : Sol x L z χ := ⟨r0, r1, hχ⟩
        obtain ⟨Y, hY, e⟩ := sol A z hs.zero
        have w := hω hs e
        have k1 := congrArg χ hτ
        rw [map_mul, map_one, w] at k1
        have k2 := (h2 A Y hY).2.1
        have k3 : ∀ j : Fin n, χ (G j) = Y (.inl j.castSucc) * χ τ := fun j => by show χ (ω j.castSucc * τ) = _; rw [map_mul, w]
        simp only [map_mul, map_add, map_sum, map_pow, map_natCast, map_ofNat, k3, mul_pow]
        rw [← Finset.sum_mul]
        generalize (∑ j : Fin n, Y (.inl j.castSucc) ^ 2) = B at *
        generalize Y (.inl (Fin.last n)) = T at *
        linear_combination -(χ τ) ^ 2 * k2 + (2 * M * (T * χ τ + 1) - χ τ) * k1
      have m1 : τ ∈ P := by
        rw [e1]
        exact P.mul_mem (natCast_mem P M) (P.add_mem (ofNat_mem P 2) (P.sum_mem fun j _ => P.pow_mem (hP j) 2))
      have m2 : ω (Fin.last n) ∈ P := hPi τ m1 _ (by rw [mul_comm]; exact hτ)
      have m3 : ∀ k, ω k ∈ P := fun k => by
        refine Fin.lastCases m2 (fun j => ?_) k
        have : ω j.castSucc = G j * ω (Fin.last n) := by
          show _ = ω j.castSucc * τ * _
          linear_combination -ω j.castSucc * hτ
        rw [this]; exact P.mul_mem (hP j) m2
      have m4 : ∀ p : MvPolynomial (Fin (n + 1)) ℚ, aeval ω p ∈ P := fun p => by
        induction p using MvPolynomial.induction_on with
        | C q => rw [aeval_C]; exact P.algebraMap_mem q
        | add p q hp hq => rw [map_add]; exact P.add_mem hp hq
        | mul_X p i hp => rw [map_mul, aeval_X]; exact P.mul_mem hp (m3 i)
      intro i
      obtain ⟨p, hp⟩ := zs_pol es t i
      have : algebraMap (CW (stepEqs E)) (BE E) (mkW (stepEqs E) (X i)) = aeval ω p := local_eq fun x hx A _ _ L z r0 r1 χ hχ => by
        have hs : Sol x L z χ := ⟨r0, r1, hχ⟩
        obtain ⟨Y, hY, e⟩ := sol A z hs.zero
        have w := hω hs e
        rw [hχ, evq_X, evq_hom, funext w, ← hp A, e]
        exact congrFun (congrArg (zs (fs es) t) (h2 A Y hY).1) i
      rw [this]; exact m4 p
  obtain ⟨φ, hφ⟩ := hiso2
  refine ⟨_, fV, PS N hE hn h0, ?_, hp, fun T hT => ?_⟩
  · have k := Fintype.card_le_of_injective (Sum.inl : ZMod ((lay E N).N1 + (lay E N).S.card + 100 + 1) →
      VV (Qc' (Nm (FI es) (FK es) (FP es) ⊕ Unit) (Km (FI es) (FK es) (FP es) ⊕ Unit) (FI es ⊕ FP es) ⊕ (FI es ⊕ FP es)) (lay E N).N1 (lay E N).M1 (lay E N).S.card) Sum.inl_injective
    rw [ZMod.card] at k
    have : N ≤ (lay E N).N1 := by show N ≤ N + _ + 100; omega
    exact lt_of_lt_of_le (by omega) k
  · obtain ⟨ψ, hψ⟩ := hiso T hT
    obtain ⟨Θ, hΘ⟩ := PtIso.homeo (W := slackEqs (PS N hE hn h0) T) (W' := Set.range g) (hψ.trans hφ.symm)
    exact ⟨ψ.trans φ.symm, hψ.trans hφ.symm⟩

/-- (5) the same with the homeomorphism of the points -/
theorem ideal_ring {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) {ys : Fin n → ℝ} (hys : ∀ k, evq ys (g k) = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ (φ : AP v T ≃ₐ[ℚ] BI (Ideal.span (Set.range g))) (Θ : NF v T ≃ₜ {y : Fin n → ℝ | ∀ f ∈ Ideal.span (Set.range g), aeval y f = 0}),
        ∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ Ideal.span (Set.range g)) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
          (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ c).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r := by
  obtain ⟨V, f, v, h1, h2, h3⟩ := ideal_poly g hys N
  exact ⟨V, f, v, h1, h2, fun T hT => by obtain ⟨φ, H⟩ := h3 T hT; exact points_iso φ H⟩

/-- **Theorem J for d = 4.** For each ideal I of ℚ[y_1, .., y_n] with a real zero there is a 4-polytope P, with more than N vertices, such that A_P is isomorphic to B_I, for each choice of the spanning forest T. The isomorphism φ belongs to a homeomorphism Θ from M(P) (the normalized slack matrices with positive entries off the incidences) to the real zeros of I: the value of φ(r) at Θ(c) is the value of r at c -/
theorem question_all {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) (hI : ∃ y : Fin n → ℝ, ∀ f ∈ I, aeval y f = 0) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧
      ∀ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) → ∃ (φ : AP v T ≃ₐ[ℚ] BI I) (Θ : NF v T ≃ₜ {y : Fin n → ℝ | ∀ f ∈ I, aeval y f = 0}),
        ∀ (c : NF v T) (p : CP v T →ₐ[ℚ] ℝ) (hp : p ∈ MP v T) (q : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℝ), (∀ s, p (mk v T (X s)) = c.1 s) →
          (∀ j, q (Ideal.Quotient.mk _ (X j)) = (Θ c).1 j) → ∀ r, atPt Set.univ q (Set.mem_univ q) (φ r) = atPt (MP v T) p hp r := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  obtain ⟨y, hy⟩ := hI
  have hg : Set.range (fun k => ((s.equivFin.symm k : s) : MvPolynomial (Fin n) ℚ)) = (s : Set (MvPolynomial (Fin n) ℚ)) := by
    ext f
    constructor
    · rintro ⟨k, rfl⟩; exact (s.equivFin.symm k).2
    · intro hf; exact ⟨s.equivFin ⟨f, hf⟩, by simp⟩
  have := ideal_ring (fun k => ((s.equivFin.symm k : s) : MvPolynomial (Fin n) ℚ)) (ys := y) (fun k => by rw [evq_real]; exact hy _ (Submodule.subset_span (s.equivFin.symm k).2)) N
  rw [hg] at this
  exact this

/-- each graph has a spanning forest, so the last quantifier of `question_all` is not empty -/
theorem forest_ex {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : ∃ T : SimpleGraph (V ⊕ Fac v), SpanForest T (graph v) := by
  obtain ⟨T, h1, h2, h3⟩ := SimpleGraph.exists_isAcyclic_reachable_eq_le (G := graph v)
  exact ⟨T, h1, h2, h3⟩

end PT4.SlackRing
