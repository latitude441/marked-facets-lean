/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.LocalIsomorphism

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
The example after Theorem J of the paper, the ring ℚ[y]/(y^m), for d = 4: the step from ℝ to ℚ. The paper deduces the example from the theorem; the files on this example have a separate proof.

=== HAND PROOF
Let G be equations over ℚ with a rational zero μ, I the ideal of G over ℚ, and O the local ring at μ of the same equations over ℝ. Let a, s be polynomials over ℚ such that a is a multiple of s in O. Then u a - h s is in I for polynomials u, h over ℚ with u(μ) = 1.
Proof. Clear the denominators: there are polynomials q, w over ℝ with q(μ) ≠ 0 and q a - w s in the ideal of G over ℝ. Choose a ℚ-linear map λ : ℝ → ℚ with λ(q(μ)) = 1. Apply λ to the coefficients; call the result Λ.
For polynomials f over ℝ and b over ℚ, Λ(f b) = Λ(f) b. So Λ takes the ideal of G over ℝ into I, and Λ(q) a - Λ(w) s is in I. Since μ is rational, Λ(q)(μ) = λ(q(μ)) = 1.

=== STATEMENTS
`La` is Λ. `descent` is the statement above.
FIDELITY. One could also compare the dimensions of A_P/M^k over ℚ and over ℝ. Here one linear map λ is enough; it says that O is faithfully flat over the local ring over ℚ, in the one form that is used.
-/

open MvPolynomial PT4.LocSch PT4.Ger
namespace PT4.SlackRing

variable {σ κ : Type}

/-- a ℚ-linear map ℝ → ℚ, applied to the coefficients -/
noncomputable def La (l : ℝ →ₗ[ℚ] ℚ) (f : MvPolynomial σ ℝ) : MvPolynomial σ ℚ := ∑ m ∈ f.support, monomial m (l (f.coeff m))

theorem La_coeff (l : ℝ →ₗ[ℚ] ℚ) (f : MvPolynomial σ ℝ) (m : σ →₀ ℕ) : (La l f).coeff m = l (f.coeff m) := by
  classical
  rw [La, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem La_add (l : ℝ →ₗ[ℚ] ℚ) (f g : MvPolynomial σ ℝ) : La l (f + g) = La l f + La l g := by
  ext m; simp [La_coeff]

theorem La_sub (l : ℝ →ₗ[ℚ] ℚ) (f g : MvPolynomial σ ℝ) : La l (f - g) = La l f - La l g := by
  ext m; simp [La_coeff]

theorem La_zero (l : ℝ →ₗ[ℚ] ℚ) : La l (0 : MvPolynomial σ ℝ) = 0 := by
  ext m; simp [La_coeff]

/-- Λ is linear over the polynomials over ℚ -/
theorem La_mul (l : ℝ →ₗ[ℚ] ℚ) (f : MvPolynomial σ ℝ) (b : MvPolynomial σ ℚ) : La l (f * map (algebraMap ℚ ℝ) b) = La l f * b := by
  classical
  ext m
  rw [La_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [La_coeff, MvPolynomial.coeff_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem La_monomial (l : ℝ →ₗ[ℚ] ℚ) (n : σ →₀ ℕ) (r : ℝ) : La l (monomial n r) = monomial n (l r) := by
  classical
  ext m
  rw [La_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero l

/-- the value of Λ(f) at a rational point is λ of the value -/
theorem La_eval (l : ℝ →ₗ[ℚ] ℚ) (μ : σ → ℚ) (f : MvPolynomial σ ℝ) : aeval μ (La l f) = l (aeval (fun i => (μ i : ℝ)) f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial n r =>
    rw [La_monomial, aeval_monomial, aeval_monomial]
    have : (n.prod fun i k => ((μ i : ℝ)) ^ k) = algebraMap ℚ ℝ (n.prod fun i k => μ i ^ k) := by
      rw [Finsupp.prod, Finsupp.prod, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow]; rfl
    rw [this, Algebra.algebraMap_self, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, mul_comm r, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => rw [La_add, map_add, map_add, map_add, hp, hq]

/-- there is a ℚ-linear map ℝ → ℚ with the value 1 at a given real number that is not 0 -/
theorem exists_lam {r : ℝ} (hr : r ≠ 0) : ∃ l : ℝ →ₗ[ℚ] ℚ, l r = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hr
  exact ⟨(f r)⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]⟩

variable (G : κ → MvPolynomial σ ℚ)

/-- the equations over ℝ -/
noncomputable def GR (k : κ) : MvPolynomial σ ℝ := map (algebraMap ℚ ℝ) (G k)

theorem La_ideal (l : ℝ →ₗ[ℚ] ℚ) {f : MvPolynomial σ ℝ} (hf : f ∈ Ideal.span (Set.range (GR G))) : La l f ∈ Ideal.span (Set.range G) := by
  have key : ∀ h : MvPolynomial σ ℝ, La l (h * f) ∈ Ideal.span (Set.range G) := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      intro h
      rw [GR, La_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
    | zero => intro h; rw [mul_zero, La_zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => intro h; rw [mul_add, La_add]; exact Ideal.add_mem _ (hx h) (hy h)
    | smul a x _ hx => intro h; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have := key 1
  rwa [one_mul] at this

variable {G}

theorem aeval_real (μ : σ → ℚ) (f : MvPolynomial σ ℚ) : aeval (fun i => (μ i : ℝ)) (map (algebraMap ℚ ℝ) f) = ((aeval μ f : ℚ) : ℝ) := by
  rw [aeval_map_algebraMap]
  exact MvPolynomial.aeval_algebraMap_apply ℝ μ f

theorem GR_zero {μ : σ → ℚ} (hμ : ∀ k, aeval μ (G k) = 0) (k : κ) : aeval (fun i => (μ i : ℝ)) (GR G k) = 0 := by
  rw [GR, aeval_real, hμ, Rat.cast_zero]

/-- the class of a polynomial over ℚ in the local ring over ℝ -/
noncomputable def toO {p : σ → ℝ} (hp : ∀ k, aeval p (GR G k) = 0) (f : MvPolynomial σ ℚ) : Ol hp := aeval (xi hp) (map (algebraMap ℚ ℝ) f)

theorem toO_mul {p : σ → ℝ} (hp : ∀ k, aeval p (GR G k) = 0) (f g : MvPolynomial σ ℚ) : toO hp (f * g) = toO hp f * toO hp g := by
  rw [toO, map_mul, map_mul]; rfl

theorem toO_sub {p : σ → ℝ} (hp : ∀ k, aeval p (GR G k) = 0) (f g : MvPolynomial σ ℚ) : toO hp (f - g) = toO hp f - toO hp g := by
  rw [toO, map_sub, map_sub]; rfl

theorem toO_pow {p : σ → ℝ} (hp : ∀ k, aeval p (GR G k) = 0) (f : MvPolynomial σ ℚ) (n : ℕ) : toO hp (f ^ n) = toO hp f ^ n := by
  rw [toO, map_pow, map_pow]; rfl

theorem toO_ideal {p : σ → ℝ} (hp : ∀ k, aeval p (GR G k) = 0) {f : MvPolynomial σ ℚ} (hf : f ∈ Ideal.span (Set.range G)) : toO hp f = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact (xiZ hp).2.2 k
  | zero => rw [toO, map_zero, map_zero]
  | add x y _ _ hx hy =>
    have : toO hp (x + y) = toO hp x + toO hp y := by rw [toO, map_add, map_add]; rfl
    rw [this, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, toO_mul, hx, mul_zero]

/-- FROM ℝ TO ℚ: if a is a multiple of s in the local ring over ℝ at a rational point μ, then u a - h s is in the ideal over ℚ, for polynomials u, h over ℚ with u(μ) = 1 -/
theorem descent {μ : σ → ℚ} (hp : ∀ k, aeval (fun i => (μ i : ℝ)) (GR G k) = 0) (a s : MvPolynomial σ ℚ) (z : Ol hp) (hz : toO hp a = z * toO hp s) :
    ∃ u h : MvPolynomial σ ℚ, aeval μ u = 1 ∧ u * a - h * s ∈ Ideal.span (Set.range G) := by
  obtain ⟨r, t, ht, e⟩ := fr hp z
  obtain ⟨r, rfl⟩ := mq_surj r
  obtain ⟨t, rfl⟩ := mq_surj t
  have e1 : aeval (xi hp) (t * map (algebraMap ℚ ℝ) a - r * map (algebraMap ℚ ℝ) s) = 0 := by
    have e2 : z * aeval (xi hp) t = aeval (xi hp) r := by rw [aeval_xi, aeval_xi]; exact e
    rw [map_sub, map_mul, map_mul]
    have hz' : aeval (xi hp) (map (algebraMap ℚ ℝ) a) = z * aeval (xi hp) (map (algebraMap ℚ ℝ) s) := hz
    rw [hz', ← e2]; ring
  rw [aeval_xi] at e1
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (Sp0 hp) (Ol hp) _).1 e1
  obtain ⟨c', hc'⟩ := mq_surj (c : Rq (GR G))
  have c0 : aeval (fun i => (μ i : ℝ)) c' ≠ 0 := by have := (mem_S hp _).1 c.2; rwa [← hc', qv_mk] at this
  have t0 : aeval (fun i => (μ i : ℝ)) t ≠ 0 := by have := (mem_S hp _).1 ht; rwa [qv_mk] at this
  rw [← hc', ← map_mul] at hc
  have hI : c' * (t * map (algebraMap ℚ ℝ) a - r * map (algebraMap ℚ ℝ) s) ∈ Ideal.span (Set.range (GR G)) := Ideal.Quotient.eq_zero_iff_mem.1 hc
  obtain ⟨l, hl⟩ := exists_lam (mul_ne_zero c0 t0)
  refine ⟨La l (c' * t), La l (c' * r), by rw [La_eval, map_mul, hl], ?_⟩
  have := La_ideal G l hI
  rwa [mul_sub, ← mul_assoc, ← mul_assoc, La_sub, La_mul, La_mul] at this

end PT4.SlackRing
