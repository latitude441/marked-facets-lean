/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowThinA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `Vc`: a linear bijection from F_r to column vectors. `du`: The vector of a form. `fo`: The form of a vector. `mP`: The vector m of a form. `lP`: The parameter (m,s) of a form. `Pv`: The vector of the parameter p: the form (K_0+s) ev_r = p_i∘B.

=== STATEMENTS
* evr_lP : a form is a multiple of the evaluation at the point r of its parameter
* fo_h0 : a multiple of ev_(q_0) does not change m
* BB_cont : The elements of the list B are continuous functions of (λ,G)
-/

/-! # Marked facet steps: window thin b

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

open PT4.Dm (EV)

open PT4.Dm.W (gA)

section vec

variable {r : ℕ}

/-- a linear bijection from F_r to column vectors -/
noncomputable def Vc (r : ℕ) : FF r ≃ₗ[ℝ] EV (r + 5) := LinearEquiv.ofFinrankEq _ _ (by simp [FF, F5]; omega)

/-- the vector of a form -/
noncomputable def du (ψ : FF r →ₗ[ℝ] ℝ) : EV (r + 5) := fun i => ψ ((Vc r).symm (Pi.single i 1))

/-- the form of a vector -/
noncomputable def fo (P : EV (r + 5)) : FF r →ₗ[ℝ] ℝ := (fv P).comp (Vc r).toLinearMap

theorem fo_app (P : EV (r + 5)) (w : FF r) : fo P w = P ⬝ᵥ Vc r w := rfl

theorem du_dot (ψ : FF r →ₗ[ℝ] ℝ) (w : FF r) : du ψ ⬝ᵥ Vc r w = ψ w := by
  have : (fv (du ψ)) = ψ.comp (Vc r).symm.toLinearMap := by
    ext i; simp [fv, du]
  have := LinearMap.congr_fun this (Vc r w)
  simpa [fv] using this

theorem fo_du (ψ : FF r →ₗ[ℝ] ℝ) : fo (du ψ) = ψ := LinearMap.ext fun w => du_dot ψ w

theorem fo_inj {P Q : EV (r + 5)} (h : fo P = fo Q) : P = Q := by
  funext i
  have := LinearMap.congr_fun h ((Vc r).symm (Pi.single i 1))
  simpa [fo_app] using this

theorem Vc_cont : Continuous (Vc r) := (Vc r).toLinearMap.continuous_of_finiteDimensional

theorem Vc_symm_cont : Continuous (Vc r).symm := (Vc r).symm.toLinearMap.continuous_of_finiteDimensional

theorem fo_cont (w : FF r) : Continuous fun P : EV (r + 5) => fo P w := by
  simp only [fo_app, dotProduct]; fun_prop

theorem fo_add (P Q : EV (r + 5)) (w : FF r) : fo (P + Q) w = fo P w + fo Q w := by simp only [fo_app, add_dotProduct]

theorem fo_smul (d : ℝ) (Q : EV (r + 5)) (w : FF r) : fo (d • Q) w = d * fo Q w := by simp only [fo_app, smul_dotProduct, smul_eq_mul]

theorem du_ev_cont {X : Type} [TopologicalSpace X] {a b c d : X → ℝ} {s : X → Fin r → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (hs : Continuous s) :
    Continuous fun t => du (ev (a t) (b t) (c t) (d t) (s t)) := by
  refine continuous_pi fun i => ?_
  simp only [du, ev_app]; fun_prop

variable (ka δ : ℝ)

/-- the vector m of a form -/
noncomputable def mP (P : EV (r + 5)) : FV r := (fun k => fo P (Lam0 ka δ 0 (Pi.single k 1, 0)) / fo P w0, fun j => fo P (Lam0 ka δ 0 (0, Pi.single j 1)) / fo P w0)

/-- the parameter (m,s) of a form -/
noncomputable def lP (K0 : ℝ) (P : EV (r + 5)) : FV r × ℝ := (mP ka δ P, fo P one1 / fo P w0 - K0)

theorem Lam0_lin (c : ℝ) (f : FV r) : Lam0 ka δ c f = c • w0 + ∑ k, f.1 k • Lam0 ka δ 0 (Pi.single k 1, 0) + ∑ j, f.2 j • Lam0 ka δ 0 (0, Pi.single j 1) := by
  refine Prod.ext ?_ ?_
  · funext k
    simp only [Lam0, Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_three]
    fin_cases k
    · simp [Pi.single_apply, ← Finset.sum_div, Finset.mul_sum, ite_div]
      rw [show ∀ S : ℝ, δ * (-S / 2) = -(δ / 2) * S from fun S => by ring, Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    all_goals simp [Pi.single_apply]
    all_goals ring
  · funext l
    simp only [Lam0, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp [Pi.single_apply, ite_div]; ring

theorem fo_Lam0 {P : EV (r + 5)} (h : fo P w0 ≠ 0) (c : ℝ) (f : FV r) : fo P (Lam0 ka δ c f) = fo P w0 * (c + dt (mP ka δ P) f) := by
  rw [Lam0_lin]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, dt, mP, mul_add, Finset.mul_sum, Fin.sum_univ_three]
  have e : ∀ x y : ℝ, fo P w0 * (x / fo P w0 * y) = y * x := fun x y => by field_simp
  simp only [e]; ring

variable {ka δ}

/-- a form is a multiple of the evaluation at the point r of its parameter -/
theorem evr_lP (hk : ka ≠ 0) (hd : δ ≠ 0) (K0 : ℝ) {P : EV (r + 5)} (h : fo P w0 ≠ 0) (h1 : fo P one1 ≠ 0) (w : FF r) : evr ka δ K0 (lP ka δ K0 P) w = fo P w / fo P one1 := by
  obtain ⟨c, f, e⟩ := Lam0_sur (ka := ka) (δ := δ) hk hd (w := w - evq w • one1) (by rw [map_sub, map_smul, evq_one]; simp)
  have e : w = Lam0 ka δ c f + evq w • one1 := by rw [← e]; abel
  rw [e, map_add, map_add, map_smul, map_smul, fo_Lam0 ka δ h]
  unfold evr
  rw [ray_Lam0 hk hd, ray_one]
  show 1 / (K0 + (fo P one1 / fo P w0 - K0)) * (c + dt (mP ka δ P) f) + _ = _
  rw [show K0 + (fo P one1 / fo P w0 - K0) = fo P one1 / fo P w0 by ring]
  simp only [smul_eq_mul]; field_simp

theorem gA_lP (hk : ka ≠ 0) (hd : δ ≠ 0) (K0 : ℝ) {P : EV (r + 5)} (h : fo P w0 ≠ 0) (h1 : fo P one1 ≠ 0) (G : FF r) : gA (Vc r one1) P (Vc r G) = Vc r (gi ka δ K0 (lP ka δ K0 P) G) := by
  unfold gA gi
  rw [map_sub, map_smul, evr_lP hk hd K0 h h1]; rfl

/-- the vector of the parameter p: the form (K_0+s) ev_r = p_i∘B -/
noncomputable def Pv (ka δ K0 : ℝ) (p : FV r × ℝ) : EV (r + 5) := du ((K0 + p.2) • evr ka δ K0 p)

theorem Pv_Lam0 (hk : ka ≠ 0) (hd : δ ≠ 0) {K0 : ℝ} {p : FV r × ℝ} (h : K0 + p.2 ≠ 0) (c : ℝ) (f : FV r) : fo (Pv ka δ K0 p) (Lam0 ka δ c f) = c + dt p.1 f := by
  unfold Pv; rw [fo_du, LinearMap.smul_apply]; unfold evr; rw [ray_Lam0 hk hd, smul_eq_mul]; field_simp

theorem Pv_w0 {K0 : ℝ} {p : FV r × ℝ} (h : K0 + p.2 ≠ 0) : fo (Pv ka δ K0 p) w0 = 1 := by
  unfold Pv; rw [fo_du, LinearMap.smul_apply]; unfold evr; rw [ray_w0, smul_eq_mul]; field_simp

theorem Pv_one {K0 : ℝ} (p : FV r × ℝ) : fo (Pv ka δ K0 p) one1 = K0 + p.2 := by
  unfold Pv; rw [fo_du, LinearMap.smul_apply]; unfold evr; rw [ray_one, smul_eq_mul, mul_one]

theorem dt_single1 (m : FV r) (k : Fin 3) : dt m (Pi.single k 1, 0) = m.1 k := by fin_cases k <;> simp [dt]

theorem dt_single2 (m : FV r) (j : Fin r) : dt m (0, Pi.single j 1) = m.2 j := by simp [dt, Pi.single_apply]

theorem lP_Pv (hk : ka ≠ 0) (hd : δ ≠ 0) {K0 : ℝ} {p : FV r × ℝ} (h : K0 + p.2 ≠ 0) : lP ka δ K0 (Pv ka δ K0 p) = p := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext k; show fo _ _ / _ = _; rw [Pv_Lam0 hk hd h, Pv_w0 h, dt_single1]; simp
  · funext j; show fo _ _ / _ = _; rw [Pv_Lam0 hk hd h, Pv_w0 h, dt_single2]; simp
  · show fo _ _ / _ - _ = _; rw [Pv_one, Pv_w0 h]; ring

theorem Pv_cont {K0 : ℝ} {p : FV r × ℝ} (h : K0 + p.2 ≠ 0) : ContinuousAt (Pv ka δ K0) p := by
  refine continuousAt_pi.2 fun i => ?_
  show ContinuousAt (fun p : FV r × ℝ => (K0 + p.2) * evr ka δ K0 p ((Vc r).symm (Pi.single i 1))) p
  have c : ContinuousAt (fun p : FV r × ℝ => evr ka δ K0 p ((Vc r).symm (Pi.single i 1))) p :=
    ContinuousAt.comp (g := fun x : (FV r × ℝ) × FF r => evr ka δ K0 x.1 x.2) (f := fun p : FV r × ℝ => (p, (Vc r).symm (Pi.single i 1))) (evr_cont h _) (continuousAt_id.prodMk continuousAt_const)
  exact (continuousAt_const.add continuousAt_snd).mul c

theorem mP_cont {P : EV (r + 5)} (h : fo P w0 ≠ 0) : ContinuousAt (mP ka δ) P := by
  refine ContinuousAt.prodMk (continuousAt_pi.2 fun k => ?_) (continuousAt_pi.2 fun j => ?_)
  · exact (fo_cont _).continuousAt.div (fo_cont _).continuousAt h
  · exact (fo_cont _).continuousAt.div (fo_cont _).continuousAt h

/-- a multiple of ev_(q_0) does not change m -/
theorem fo_h0 (P : EV (r + 5)) (d : ℝ) (c : ℝ) (f : FV r) : fo (P + d • du evq) (Lam0 ka δ c f) = fo P (Lam0 ka δ c f) := by
  rw [fo_add, fo_smul, fo_du, evq_Lam0, mul_zero, add_zero]

theorem fo_h0w (P : EV (r + 5)) (d : ℝ) : fo (P + d • du evq) w0 = fo P w0 := by rw [fo_add, fo_smul, fo_du, evq_w0, mul_zero, add_zero]

theorem fo_h0o (P : EV (r + 5)) (d : ℝ) : fo (P + d • du evq) one1 = fo P one1 + d := by rw [fo_add, fo_smul, fo_du, evq_one, mul_one]

theorem mP_h0 (P : EV (r + 5)) (d : ℝ) : mP ka δ (P + d • du evq) = mP ka δ P := by
  unfold mP; simp only [fo_h0, fo_h0w]

end vec

section list

variable {r : ℕ} {I V J : Type} [Fintype V]

/-- the elements of the list B are continuous functions of (λ,G) -/
theorem BB_cont {ka δ K0 : ℝ} {F : (I → FV r) → V → FV r} {la : I → FV r × ℝ} {G : I → FF r} (hF : ContinuousAt F fun i => (la i).1) (hs : ∀ i, K0 + (la i).2 ≠ 0) (a : V ⊕ I) :
    ContinuousAt (fun x : (I → FV r × ℝ) × (I → FF r) => BB ka δ K0 (F fun i => (x.1 i).1) x.1 x.2 a) (la, G) := by
  rcases a with ν | i
  · have cm : ContinuousAt (fun x : (I → FV r × ℝ) × (I → FF r) => fun i => (x.1 i).1) (la, G) :=
      (continuous_pi fun i => continuous_fst.comp ((continuous_apply i).comp continuous_fst)).continuousAt
    have cw : Continuous fun f : FV r => Lam0 ka δ 1 f := by
      unfold Lam0
      have c2 : Continuous fun f : FV r => fun j => f.2 j / ka := by fun_prop
      have k1 : Continuous fun f : FV r => (![-(∑ j, f.2 j / ka) / 2, f.1 0, f.1 1 / ka / 2, f.1 2 / ka, -(f.1 1 / ka / 2)] : Fin 5 → ℝ) := by
        refine continuous_pi fun k => ?_
        fin_cases k <;> simp <;> fun_prop
      have k2 : Continuous fun f : FV r => ((![-(∑ j, f.2 j / ka) / 2, f.1 0, f.1 1 / ka / 2, f.1 2 / ka, -(f.1 1 / ka / 2)], fun j => f.2 j / ka) : FF r) := k1.prodMk c2
      exact continuous_const.add (k2.const_smul δ)
    have c1 : ContinuousAt (fun x : (I → FV r × ℝ) × (I → FF r) => F (fun i => (x.1 i).1) ν) (la, G) :=
      ContinuousAt.comp (g := fun m => F m ν) (f := fun x : (I → FV r × ℝ) × (I → FF r) => fun i => (x.1 i).1) ((continuousAt_pi.1 hF) ν) cm
    exact cw.continuousAt.comp (f := fun x : (I → FV r × ℝ) × (I → FF r) => F (fun i => (x.1 i).1) ν) c1
  · have c : ContinuousAt (fun x : (I → FV r × ℝ) × (I → FF r) => evr ka δ K0 (x.1 i) (x.2 i)) (la, G) := pair_cont (φ := fun p G => evr ka δ K0 p G) i i (evr_cont (hs i) _)
    exact ((continuous_apply i).comp continuous_snd).continuousAt.sub (c.smul continuousAt_const)

theorem LL_cont {b : FF r} (h : b.1 4 ≠ 0) (x z : ℝ) (s : Fin r → ℝ) : ContinuousAt (fun b : FF r => LL b x z s) b := by
  unfold LL
  refine ContinuousAt.div ?_ ?_ h
  · fun_prop
  · fun_prop

theorem ht_cont [Finite J] {B : Type} (D : LD r B J) {b : B → FF r} (h : ∀ j, (b (D.q j)).1 4 ≠ 0) : ContinuousAt D.ht b :=
  continuousAt_pi.2 fun j => ContinuousAt.comp (g := fun b : FF r => LL b (D.x0 j) (D.z0 j) (D.s0 j)) (f := fun b : B → FF r => b (D.q j)) (LL_cont (h j) _ _ _) (continuous_apply _).continuousAt

theorem gi_shift (ka δ K0 : ℝ) (p : FV r × ℝ) (G : FF r) (t : ℝ) : gi ka δ K0 p (G - t • one1) = gi ka δ K0 p G := by
  unfold gi
  rw [map_sub, map_smul, show evr ka δ K0 p one1 = 1 from ray_one _ _, smul_eq_mul, mul_one, sub_smul]; abel

end list

end PaperM
