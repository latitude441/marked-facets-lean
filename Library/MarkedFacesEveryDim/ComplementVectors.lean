/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.MatrixProduct
public import Library.MarkedFacesEveryDim.FanStatements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Vectors that span the complement of a moving vector, every dimension.
(1) `dv_std`: for the constant vector e_a take f_u = e_u for u not a, f_a = 0, and subtract the sum of all f from f_a. (2) `dv_step`: let the d_u belong to v, and let w . v be nowhere 0. Put d'_u = d_u - ((w . d_u) / (w . v)) v. Then w . d'_u = 0 and the sum is 0. If c . d'_u = 0 for all u, put r = (c . v) / (w . v); then (c - r w) . d_u = 0 for all u, so c - r w = t v; the product with v gives 0 = t (v . v), so t = 0 and c = r w. (3) `osc_path`: finitely many functions on [0,1] x S with values in [-1,1]: there are functions 0 = u_0, .., u_m = 1 on S so that from u_i(y) to u_(i+1)(y) the sum of all changes is below a given number (`osc_steps`). (4) Let v(t,y) = z(t y) / |z(t y)|. At t = 0 it is a constant vector v_0; some coordinate a of it is not 0. By (1) and (2) there are vectors for v_0. In a chain with steps below 1 we have v_(i+1) . v_i >= 1 - (sum of the changes) > 0, because the entries are at most 1. So (2) leads to v(1,y) = z(y) / |z(y)|.

Notes on the statements. The four properties that the fan proof uses are proved directly, without a rotation. The base must be R^s: over the unit sphere of R^n and for z(y) = y the vectors d_1, .., d_(n-1) would be a frame of the tangent spaces, which exists only for n = 1, 2, 4, 8 (a known theorem that is not used here). n = 0 and n = 1 are allowed (n = 0: no such z).
Here csa means continuous and semialgebraic, with real algebraic coefficients.

=== STATEMENTS
* `moveN`, every n. let z(y), y in R^s, be a vector of R^n with continuous semialgebraic entries (real algebraic coefficients) that is never 0. Then there are n vectors d_0(y), .., d_(n-1)(y) with entries of the same kind, orthogonal to z(y), with the sum 0, so that each vector orthogonal to all of them is a multiple of z(y).
* `Dv`: n vectors orthogonal to v(y), with the sum 0, that span the orthogonal complement of v(y); entries in F
* `dv_std`: the start: a coordinate vector
* `dv_step`: one step: along v, from the complement of v to the complement of w, if v . w is not 0
* `dv_chain`: along a chain of vectors in which neighbours are not orthogonal
* `osc_path`: THE UNIFORM PARTITION for a finite family of csa functions on [0,1] x S with values in [-1,1]
* `cdt_ray`: the family f(t y) on [0,1] x R^k
-/

/-! # Marked faces every dim: complement vectors

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.De

open PT4.Dm

open PT4.Jc (FunCls DF CD CDT cdt_cls Dn cu Jm osc_steps)

open PT4.Jf (cd_cls)

open PT4.Jl (CV cls_dot cls_sum cls_sub cls_neg cls_zero cls_one)

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

section lin

variable {S : Type} {F : Set (S → ℝ)}

/-- n vectors orthogonal to v(y), with the sum 0, that span the orthogonal complement of v(y); entries in F -/
structure Dv (F : Set (S → ℝ)) (v : S → EV n) (d : S → Fin n → EV n) : Prop where
  cl : ∀ u, CV F fun y => d y u
  or : ∀ y u, v y ⬝ᵥ d y u = 0
  su : ∀ y, ∑ u, d y u = 0
  sp : ∀ y (c : EV n), (∀ u, c ⬝ᵥ d y u = 0) → ∃ t : ℝ, c = t • v y

/-- the start: a coordinate vector -/
theorem dv_std (hF : FunCls F) (a : Fin n) : ∃ d, Dv F (fun _ => Pi.single a 1) d := by
  let f : Fin n → EV n := fun u => if u = a then 0 else Pi.single u 1
  have fr : ∀ u, CV F fun _ => f u := fun u i => by
    by_cases q : u = a
    · simpa [f, q] using cls_zero hF
    · by_cases r : i = u
      · subst r; simpa [f, q] using cls_one hF
      · simpa [f, q, r] using cls_zero hF
  have fo : ∀ u, (Pi.single a 1 : EV n) ⬝ᵥ f u = 0 := fun u => by
    by_cases q : u = a
    · simp [f, q]
    · simp [f, q, Ne.symm q]
  refine ⟨fun _ u => f u - if u = a then ∑ b, f b else 0, fun u => CV.sub hF (fr u) ?_, fun _ u => ?_, fun _ => ?_, fun _ c hc => ⟨c a, ?_⟩⟩
  · by_cases q : u = a
    · simpa [q] using CV.sum hF fr
    · simpa [q] using CV.zero hF
  · rw [dotProduct_sub, fo, zero_sub, neg_eq_zero]
    split_ifs
    · rw [dotProduct_sum]; exact Finset.sum_eq_zero fun b _ => fo b
    · exact dotProduct_zero _
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a), sub_self]
  · funext u
    by_cases q : u = a
    · subst q; simp
    · have := hc u
      simp only [f, ite_eq_right q, sub_zero, dotProduct_single, mul_one] at this
      simp [this, q]

/-- one step: along v, from the complement of v to the complement of w, if v . w is not 0 -/
theorem dv_step (hF : FunCls F) {v w : S → EV n} {d : S → Fin n → EV n} (H : Dv F v d) (vr : CV F v) (wr : CV F w) (h : ∀ y, w y ⬝ᵥ v y ≠ 0) : ∃ d', Dv F w d' := by
  refine ⟨fun y u => d y u - ((w y ⬝ᵥ d y u) * (w y ⬝ᵥ v y)⁻¹) • v y, fun u => CV.sub hF (H.cl u) (CV.smul hF (hF.mul _ (CV.dot hF wr (H.cl u)) _ (hF.inv _ (CV.dot hF wr vr) h)) vr), fun y u => ?_, fun y => ?_, fun y c hc => ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, inv_mul_cancel_right₀ (h y), sub_self]
  · rw [Finset.sum_sub_distrib, H.su, ← Finset.sum_smul, ← Finset.sum_mul, ← dotProduct_sum, H.su, dotProduct_zero, zero_mul, zero_smul, sub_zero]
  · let r : ℝ := (c ⬝ᵥ v y) * (w y ⬝ᵥ v y)⁻¹
    obtain ⟨t, ht⟩ := H.sp y (c - r • w y) fun u => by
      have := hc u
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ← this]; simp only [r]; ring
    have v0 : v y ⬝ᵥ v y ≠ 0 := fun q => h y (by rw [dotProduct_self_eq_zero.1 q, dotProduct_zero])
    have e := congrArg (· ⬝ᵥ v y) ht
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, r, inv_mul_cancel_right₀ (h y), sub_self] at e
    rw [(mul_eq_zero.1 e.symm).resolve_right v0, zero_smul] at ht
    exact ⟨r, sub_eq_zero.1 ht⟩

/-- along a chain of vectors in which neighbours are not orthogonal -/
theorem dv_chain (hF : FunCls F) {m : ℕ} {v : ℕ → S → EV n} (vr : ∀ k, CV F (v k)) (h : ∀ k < m, ∀ y, v (k + 1) y ⬝ᵥ v k y ≠ 0) (h0 : ∃ d, Dv F (v 0) d) : ∀ k ≤ m, ∃ d, Dv F (v k) d := fun k => by
  induction k with
  | zero => exact fun _ => h0
  | succ k ih => intro hk; obtain ⟨d, H⟩ := ih (by omega); exact dv_step hF H (vr k) (vr (k + 1)) (h k (by omega))

end lin

section sa

variable {k : Type} [Finite k] {S : Set (k → ℝ)}

/-- THE UNIFORM PARTITION for a finite family of csa functions on [0,1] x S with values in [-1,1] -/
theorem osc_path (hS : Dn fun y => y ∈ S) {ι : Type} [Fintype ι] {O : ι → I × S → ℝ} (Oc : ∀ i, O i ∈ CDT S) (Ob : ∀ i x, |O i x| ≤ 1) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (m : ℕ) (Q : ℕ → ι → S → ℝ), (∀ k i, Q k i ∈ CD S) ∧ (∀ k y, ∃ t, ∀ i, Q k i y = O i (t, y)) ∧ (∀ i y, Q 0 i y = O i (0, y)) ∧ (∀ i y, Q m i y = O i (1, y)) ∧
      ∀ k < m, ∀ y, ∑ i, |Q (k + 1) i y - Q k i y| < δ := by
  obtain ⟨ε, ε0, hε⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
  have ε0' : (0 : ℚ) < ε := by exact_mod_cast ε0
  choose cR f' hf' ef using Oc
  let cp : ℝ → ℝ := fun t => max 0 (min 1 t)
  let pj : ℝ → I := Set.projIcc 0 1 zero_le_one
  have pv : ∀ t, ((pj t : I) : ℝ) = cp t := fun t => Set.coe_projIcc 0 1 zero_le_one t
  let G : ι → (k ⊕ Unit → ℝ) → ℝ := fun q z => max (-1) (min (f' q (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) 1)
  have Gd : ∀ q, DF (G q) := fun q => by
    have h1 := (hf' q).comp (f := Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ()))) (by
      rintro (i | i)
      · exact DF.crd _
      · have := (DF.rat (k := k ⊕ Unit) 0).max ((DF.rat 1).min (DF.crd (.inr ())))
        simp only [Rat.cast_zero, Rat.cast_one] at this
        exact this)
    have e' : (fun z : k ⊕ Unit → ℝ => f' q (Sum.elim (fun i => z (.inl i)) fun _ => cp (z (.inr ())))) = fun z => f' q fun i => (Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ z => cp (z (.inr ())) : k ⊕ Unit → (k ⊕ Unit → ℝ) → ℝ) i z := by
      funext z; congr 1; funext i; rcases i with i | i <;> rfl
    rw [← e'] at h1
    have := (DF.rat (k := k ⊕ Unit) (-1)).max (h1.min (DF.rat 1))
    simpa only [Rat.cast_neg, Rat.cast_one] using this
  have Gb : ∀ q z, |G q z| ≤ 1 := fun q z => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have Gv : ∀ q (y : S) t, cu G S q y t = O q (pj t, y) := fun q y t => by
    show max (-1) (min (f' q (Sum.elim y.1 fun _ => cp t)) 1) = _
    have h := ef q (pj t, y)
    simp only [pv] at h
    rw [h]
    have := abs_le.1 (Ob q (pj t, y))
    rw [min_eq_left this.2, max_eq_right this.1]
  have Gc : ∀ q, Continuous fun p : S × ℝ => cu G S q p.1 p.2 := fun q => by
    simp only [Gv]
    exact (cR q).comp ((continuous_projIcc.comp continuous_snd).prodMk continuous_fst)
  obtain ⟨m, u, uc, ud, u01, u0, um, uj⟩ := osc_steps hS Gd Gb Gc ε0'
  refine ⟨m, fun k i y => cu G S i y (u k y), fun n i => ⟨(Gc i).comp (continuous_id.prodMk (uc n)), ?_⟩, fun k y => ⟨pj (u k y), fun i => Gv i y _⟩, fun i y => ?_, fun i y => ?_, fun n hn y => ?_⟩
  · obtain ⟨u', h1, h2⟩ := ud n
    refine ⟨_, (Gd i).comp (f := Sum.elim (fun i (z : k → ℝ) => z i) fun _ => u') (by rintro (i | i); exacts [DF.crd _, h1]), fun y => ?_⟩
    refine Eq.trans ?_ (congrArg (fun t => G i (Sum.elim y.1 fun _ => t)) (h2 y))
    have q : (fun a => (Sum.elim (fun i (z : k → ℝ) => z i) fun _ => u' : k ⊕ Unit → (k → ℝ) → ℝ) a y.1) = Sum.elim y.1 fun _ => u' y.1 := funext fun a => by rcases a with a | a <;> rfl
    exact congrArg (G i) q
  · show cu G S i y (u 0 y) = _; rw [Gv, u0, show pj 0 = 0 from Set.projIcc_left _]
  · show cu G S i y (u m y) = _; rw [Gv, um, show pj 1 = 1 from Set.projIcc_right _]
  · have h1 := uj n hn y
    show Jm (cu G S) y (u n y) (u (n + 1) y) < δ
    linarith

/-- the family f(t y) on [0,1] x R^k -/
theorem cdt_ray {f : ↥(Set.univ : Set (k → ℝ)) → ℝ} (h : f ∈ CD (Set.univ : Set (k → ℝ))) : (fun x : I × ↥(Set.univ : Set (k → ℝ)) => f ⟨fun i => x.1.1 * x.2.1 i, trivial⟩) ∈ CDT (Set.univ : Set (k → ℝ)) := by
  obtain ⟨c, a, a1, a2⟩ := h
  refine ⟨c.comp (Continuous.subtype_mk (continuous_pi fun i => (continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _), _, a1.comp (f := fun i z => z (.inr ()) * z (.inl i)) fun i => (DF.crd _).mul (DF.crd _), fun x => ?_⟩
  exact a2 ⟨fun i => x.1.1 * x.2.1 i, trivial⟩

end sa

/-- `MoveN n`, for every n -/
theorem moveN (n : ℕ) : PT4.Dg.MoveN n := by
  intro s _ z zr z0
  let U : Set (s → ℝ) := Set.univ
  have hF := cd_cls U
  have hG := cdt_cls U
  have hS : Dn fun y => y ∈ U := (Dn.triv True).congr fun _ => by simp [U]
  let r : I × U → U := fun x => ⟨fun i => x.1.1 * x.2.1 i, trivial⟩
  have p0 : ∀ y, 0 < z y ⬝ᵥ z y := fun y => lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun q => z0 y (dotProduct_self_eq_zero.1 q.symm)
  have s0 : ∀ y, 0 < √(z y ⬝ᵥ z y) := fun y => Real.sqrt_pos.2 (p0 y)
  let O : Fin n → I × U → ℝ := fun i x => z (r x) i * (√(z (r x) ⬝ᵥ z (r x)))⁻¹
  have zc : ∀ i, (fun x => z (r x) i) ∈ CDT U := fun i => cdt_ray (zr i)
  have Oc : ∀ i, O i ∈ CDT U := fun i => hG.mul _ (zc i) _ (hG.inv _ (hG.sqrt _ (cls_dot hG zc zc) fun x => p0 _) fun x => (s0 _).ne')
  have O1 : ∀ x, ∑ i, O i x * O i x = 1 := fun x => by
    have e : ∀ i, O i x * O i x = (z (r x) i * z (r x) i) * ((√(z (r x) ⬝ᵥ z (r x)))⁻¹ * (√(z (r x) ⬝ᵥ z (r x)))⁻¹) := fun i => by simp only [O]; ring
    simp only [e]
    rw [← Finset.sum_mul, ← mul_inv, Real.mul_self_sqrt (p0 _).le]
    exact mul_inv_cancel₀ (p0 _).ne'
  have Ob : ∀ i x, |O i x| ≤ 1 := fun i x => abs_le_one_iff_mul_self_le_one.2 (by
    rw [← O1 x]; exact Finset.single_le_sum (f := fun i => O i x * O i x) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i))
  obtain ⟨m, Q, q1, q2, q3, q4, q5⟩ := osc_path hS Oc Ob one_pos
  let v : ℕ → U → EV n := fun k y i => Q k i y
  have vr : ∀ k, CV (CD U) (v k) := fun k i => q1 k i
  have st : ∀ k < m, ∀ y, v (k + 1) y ⬝ᵥ v k y ≠ 0 := fun k hk y => by
    obtain ⟨t, ht⟩ := q2 k y
    have h1 : v k y ⬝ᵥ v k y = 1 := by
      show ∑ i, Q k i y * Q k i y = 1; simp only [ht]; exact O1 _
    have h2 : |(v (k + 1) y - v k y) ⬝ᵥ v k y| < 1 := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans_lt (q5 k hk y)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by show |Q k i y| ≤ 1; rw [ht]; exact Ob _ _)
    rw [sub_dotProduct, h1] at h2
    have := (abs_lt.1 h2).1
    intro q; rw [q] at this; linarith
  have o : U := ⟨0, trivial⟩
  have r0 : ∀ y, r (0, y) = ⟨0, trivial⟩ := fun y => Subtype.ext (funext fun i => by show ((0 : I) : ℝ) * _ = 0; simp)
  have r1 : ∀ y, r (1, y) = y := fun y => Subtype.ext (funext fun i => by show ((1 : I) : ℝ) * _ = _; simp)
  have e0 : v 0 = fun _ => v 0 o := by
    funext y i; show Q 0 i y = Q 0 i o
    rw [q3, q3]; simp only [O, r0]
  obtain ⟨a, ha⟩ : ∃ a, v 0 o a ≠ 0 := by
    by_contra q; push Not at q
    have := O1 (0, o)
    rw [Finset.sum_eq_zero fun i _ => by rw [← q3]; exact mul_eq_zero_of_left (q i) _] at this
    exact zero_ne_one this
  have h0 : ∃ d, Dv (CD U) (v 0) d := by
    obtain ⟨d, H⟩ := dv_std hF a
    refine dv_step hF H (fun i => ?_) (vr 0) fun y => ?_
    · by_cases q : i = a
      · subst q; simpa using cls_one hF
      · simpa [q] using cls_zero hF
    · rw [e0]; simpa using ha
  obtain ⟨d, H⟩ := dv_chain hF vr st h0 m le_rfl
  have em : ∀ y, v m y = (√(z y ⬝ᵥ z y))⁻¹ • z y := fun y => by
    funext i; show Q m i y = _; rw [q4]; simp only [O, r1, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨d, H.cl, fun y u => ?_, H.su, fun y c hc => ?_⟩
  · have := H.or y u
    rw [em, smul_dotProduct, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (s0 y).ne')
  · obtain ⟨t, ht⟩ := H.sp y c hc
    exact ⟨t * (√(z y ⬝ᵥ z y))⁻¹, by rw [ht, em, smul_smul]⟩

end PT4.De
