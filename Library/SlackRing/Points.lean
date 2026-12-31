/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.LocalGlobal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
Theorem J of the paper, for d = 4: the last clause, that the isomorphism induces a homeomorphism M(P) → S, regular in both directions.

=== HAND PROOF
Let R = `At S` and R' = `At S'` be two localized rings with the names X_i and X'_j, and φ : R ≅ R' an isomorphism over ℚ that takes the points of S' to the points of S, and takes all of them (`PtIso`). So for each x in S there is one x' in S' with φ(r)(x') = r(x) for all r in R, and conversely.
In coordinates x'_j = φ⁻¹(X'_j)(x) and x_i = φ(X_i)(x'). An element of R is a/s with polynomials a, s over ℚ, s without a zero on S. So its value is a continuous function of the coordinates of x (`val_cont`). So x ↦ x' is a homeomorphism, and it is given in both directions by quotients of polynomials over ℚ.

=== STATEMENTS
`PtIso`, `Cd`, `val_cont`, `PtIso.homeo`.
FIDELITY. `Cd S` is the set of the coordinate vectors of the points of S, in ℝ^σ with the usual topology.
-/

open MvPolynomial
namespace PT4.SlackRing

section gen

variable {C C' C'' : Type} [CommRing C] [Algebra ℚ C] [CommRing C'] [Algebra ℚ C'] [CommRing C''] [Algebra ℚ C''] {S : Set (C →ₐ[ℚ] ℝ)} {S' : Set (C' →ₐ[ℚ] ℝ)} {S'' : Set (C'' →ₐ[ℚ] ℝ)}

/-- the isomorphism φ takes the points of S' to points of S, and each point of S is taken -/
def PtIso (φ : At S ≃ₐ[ℚ] At S') : Prop :=
  (∀ x' (h' : x' ∈ S'), ∃ x, ∃ h : x ∈ S, ∀ r, atPt S' x' h' (φ r) = atPt S x h r) ∧ ∀ x (h : x ∈ S), ∃ x', ∃ h' : x' ∈ S', ∀ r, atPt S' x' h' (φ r) = atPt S x h r

theorem PtIso.symm {φ : At S ≃ₐ[ℚ] At S'} (H : PtIso φ) : PtIso φ.symm :=
  ⟨fun x h => by obtain ⟨x', h', e⟩ := H.2 x h; exact ⟨x', h', fun r => by rw [← e, φ.apply_symm_apply]⟩,
    fun x' h' => by obtain ⟨x, h, e⟩ := H.1 x' h'; exact ⟨x, h, fun r => by rw [← e, φ.apply_symm_apply]⟩⟩

theorem PtIso.trans {φ : At S ≃ₐ[ℚ] At S'} {ψ : At S' ≃ₐ[ℚ] At S''} (H : PtIso φ) (K : PtIso ψ) : PtIso (φ.trans ψ) :=
  ⟨fun x'' h'' => by
      obtain ⟨x', h', e'⟩ := K.1 x'' h''
      obtain ⟨x, h, e⟩ := H.1 x' h'
      exact ⟨x, h, fun r => (e' _).trans (e r)⟩,
    fun x h => by
      obtain ⟨x', h', e⟩ := H.2 x h
      obtain ⟨x'', h'', e'⟩ := K.2 x' h'
      exact ⟨x'', h'', fun r => (e' _).trans (e r)⟩⟩

theorem atPt_congr {x y : C →ₐ[ℚ] ℝ} (e : x = y) (hx : x ∈ S) (hy : y ∈ S) (r : At S) : atPt S x hx r = atPt S y hy r := by subst e; rfl

end gen

section

variable {σ σ' : Type} {W : Set (MvPolynomial σ ℚ)} {W' : Set (MvPolynomial σ' ℚ)} {S : Set (CW W →ₐ[ℚ] ℝ)} {S' : Set (CW W' →ₐ[ℚ] ℝ)}

/-- the coordinate vectors of the points of S -/
def Cd (S : Set (CW W →ₐ[ℚ] ℝ)) : Set (σ → ℝ) := {c | ∃ x ∈ S, ∀ i, x (mkW W (X i)) = c i}

theorem pt_ext {x y : CW W →ₐ[ℚ] ℝ} (h : ∀ i, x (mkW W (X i)) = y (mkW W (X i))) : x = y := AlgHom.ext fun c => by
  obtain ⟨f, rfl⟩ := mkW_surj c
  rw [pt_val, pt_val y, funext h]

/-- the value of an element of the localized ring is continuous in the coordinates of the point -/
theorem val_cont {Y : Type} [TopologicalSpace Y] (p : Y → (CW W →ₐ[ℚ] ℝ)) (hp : ∀ y, p y ∈ S) (hc : Continuous fun y i => p y (mkW W (X i))) (b : At S) :
    Continuous fun y => atPt S (p y) (hp y) b := by
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (NoZero S) b
  obtain ⟨a, rfl⟩ := mkW_surj r
  obtain ⟨d, hd⟩ := mkW_surj (s : CW W)
  have pc : ∀ f : MvPolynomial σ ℚ, Continuous fun y => p y (mkW W f) := fun f => by
    have : (fun y => p y (mkW W f)) = fun y => eval (fun i => p y (mkW W (X i))) (map (algebraMap ℚ ℝ) f) := funext fun y => by
      rw [pt_val, ← evq_real, evq_def, ← MvPolynomial.coe_aeval_eq_eval]; rfl
    rw [this]; exact (MvPolynomial.continuous_eval _).comp hc
  have ne : ∀ y, p y (mkW W d) ≠ 0 := fun y => by rw [hd]; exact s.2 _ (hp y)
  have : (fun y => atPt S (p y) (hp y) b) = fun y => p y (mkW W a) / p y (mkW W d) := funext fun y => by
    have k := congrArg (atPt S (p y) (hp y)) e
    rw [map_mul, atPt_alg, atPt_alg, ← hd] at k
    exact (eq_div_iff (ne y)).2 k
  rw [this]; exact (pc a).div (pc d) ne

/-- THE HOMEOMORPHISM OF AN ISOMORPHISM THAT TAKES POINTS TO POINTS: the value of φ(r) at Θ(c) is the value of r at c -/
theorem PtIso.homeo {φ : At S ≃ₐ[ℚ] At S'} (H : PtIso φ) : ∃ Θ : Cd S ≃ₜ Cd S', ∀ (c : Cd S) x (hx : x ∈ S) x' (hx' : x' ∈ S'), (∀ i, x (mkW W (X i)) = c.1 i) → (∀ j, x' (mkW W' (X j)) = (Θ c).1 j) →
    ∀ r, atPt S' x' hx' (φ r) = atPt S x hx r := by
  choose p hp hpc using fun c : Cd S => c.2
  choose p' hp' hpc' using fun c : Cd S' => c.2
  let f : Cd S → Cd S' := fun c => ⟨fun j => atPt S (p c) (hp c) (φ.symm (algebraMap (CW W') (At S') (mkW W' (X j)))), by
    obtain ⟨x', h', e⟩ := H.2 _ (hp c)
    exact ⟨x', h', fun j => by rw [← atPt_alg S' x' h']; refine Eq.trans ?_ (e _); rw [φ.apply_symm_apply]⟩⟩
  let g : Cd S' → Cd S := fun c => ⟨fun i => atPt S' (p' c) (hp' c) (φ (algebraMap (CW W) (At S) (mkW W (X i)))), by
    obtain ⟨x, h, e⟩ := H.1 _ (hp' c)
    exact ⟨x, h, fun i => by rw [← atPt_alg S x h]; exact (e _).symm⟩⟩
  have k1 : ∀ c r, atPt S' (p' (f c)) (hp' (f c)) (φ r) = atPt S (p c) (hp c) r := fun c r => by
    obtain ⟨x', h', e⟩ := H.2 _ (hp c)
    have : p' (f c) = x' := pt_ext fun j => by rw [hpc', ← atPt_alg S' x' h']; refine (e _).symm.trans ?_; rw [φ.apply_symm_apply]
    rw [atPt_congr this _ h', e]
  have k2 : ∀ c r, atPt S' (p' c) (hp' c) (φ r) = atPt S (p (g c)) (hp (g c)) r := fun c r => by
    obtain ⟨x, h, e⟩ := H.1 _ (hp' c)
    have : p (g c) = x := pt_ext fun i => by rw [hpc, ← atPt_alg S x h]; exact e _
    rw [atPt_congr this _ h, e]
  refine ⟨⟨⟨f, g, fun c => Subtype.ext (funext fun i => ?_), fun c => Subtype.ext (funext fun j => ?_)⟩, ?_, ?_⟩, fun c x hx x' hx' e e' r => ?_⟩
  · show atPt S' (p' (f c)) (hp' (f c)) (φ _) = c.1 i
    rw [k1, atPt_alg, hpc]
  · show atPt S (p (g c)) (hp (g c)) (φ.symm _) = c.1 j
    rw [← k2, φ.apply_symm_apply, atPt_alg, hpc']
  · refine Continuous.subtype_mk (continuous_pi fun j => val_cont p hp ?_ _) _
    rw [show (fun y i => p y (mkW W (X i))) = Subtype.val from funext fun y => funext fun i => hpc y i]; exact continuous_subtype_val
  · refine Continuous.subtype_mk (continuous_pi fun i => val_cont p' hp' ?_ _) _
    rw [show (fun y i => p' y (mkW W' (X i))) = Subtype.val from funext fun y => funext fun i => hpc' y i]; exact continuous_subtype_val
  · have a : x = p c := pt_ext fun i => (e i).trans (hpc c i).symm
    have b : x' = p' (f c) := pt_ext fun j => (e' j).trans (hpc' (f c) j).symm
    rw [atPt_congr a hx (hp c), atPt_congr b hx' (hp' _), k1]

end

end PT4.SlackRing
