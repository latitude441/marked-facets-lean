/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.DerivativeSigns
public import Library.TwoPolygonsJointAll.Models
public import Library.TwoPolygonsJointAll.FrameChoice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Nh E H`: the continuous semialgebraic functions h on the basic set S that become regular on a further model of each model of S.

Functions that become regular on a model, and an implicit function.
The zero is unique (`br_root`). Continuous: for u > h(y0) near h(y0) the point u is in Tm of P_y0 and Br(u) > 0; both are true for y near y0, so h(y) < u, because Br increases; the same below. Semialgebraic: h(y) is the only z with finitely many polynomial conditions. Model: on a model where all a_j are regular, add the coordinate z with the strict inequalities e_k P_y^(k)(z) > 0 and the equation Br = 0 (its numerator); this set is the graph of h.

Notes on the statements. No cited theorem. S may be empty and is not assumed closed.

=== STATEMENTS
* Nh, nh_expl, nh_fin, nh_add, nh_mul, nh_inv, impl : Functions that become regular on a model, and an implicit function. `Nh E H`: the continuous semialgebraic functions h on the basic set S that become regular on a further model of each model of S.
-/

/-! # Marked facets exact: implicit function

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Polynomial Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Cx

open PT4.Fp PT4.Jc PT4.Jm

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-- the class: continuous semialgebraic, and regular on a further model of each model -/
def Nh (E H : Finset (MvPolynomial s ℚ)) : Set (Basic E H → ℝ) :=
  {h | h ∈ CD (Basic E H) ∧ ∀ (t : Type) [Fintype t] (E0 H0 : Finset (MvPolynomial t ℚ)) (θ0 : Basic E0 H0 ≃ₜ Basic E H), IsModel E H E0 H0 θ0 →
    ∃ (t' : Type) (_ : Fintype t') (E1 H1 : Finset (MvPolynomial t' ℚ)) (θ : Basic E1 H1 ≃ₜ Basic E0 H0), IsModel E0 H0 E1 H1 θ ∧ Reg E1 H1 fun y => h (θ0 (θ y))}

theorem nh_expl {h : Basic E H → ℝ} (e : Expl E H h) : h ∈ Nh E H := ⟨expl_cd e, fun t _ E0 H0 θ0 m => expl_model e t E0 H0 θ0 m⟩

theorem nh_fink : ∀ (k : ℕ) (f : Fin k → Basic E H → ℝ), (∀ i, f i ∈ Nh E H) → ∀ (t : Type) [Fintype t] (E0 H0 : Finset (MvPolynomial t ℚ)) (θ0 : Basic E0 H0 ≃ₜ Basic E H), IsModel E H E0 H0 θ0 →
    ∃ (t' : Type) (_ : Fintype t') (E1 H1 : Finset (MvPolynomial t' ℚ)) (θ : Basic E1 H1 ≃ₜ Basic E0 H0), IsModel E0 H0 E1 H1 θ ∧ ∀ i, Reg E1 H1 fun y => f i (θ0 (θ y))
  | 0, _, _, t, _, E0, H0, _, _ => ⟨t, inferInstance, E0, H0, Homeomorph.refl _, isM_refl, fun i => i.elim0⟩
  | k + 1, f, hf, t, _, E0, H0, θ0, m0 => by
    obtain ⟨t1, _, E1, H1, θ1, m1, r1⟩ := nh_fink k (fun i => f i.castSucc) (fun i => hf _) t E0 H0 θ0 m0
    obtain ⟨t2, _, E2, H2, θ2, m2, r2⟩ := (hf (Fin.last k)).2 t1 E1 H1 (θ1.trans θ0) (isM_trans m0 m1)
    exact ⟨t2, inferInstance, E2, H2, θ2.trans θ1, isM_trans m1 m2, fun i => Fin.lastCases (motive := fun i => Reg E2 H2 fun y => f i (θ0 ((θ2.trans θ1) y))) r2 (fun i => pullM m2 (r1 i)) i⟩

theorem nh_fin {I : Type} [Fintype I] {f : I → Basic E H → ℝ} (hf : ∀ i, f i ∈ Nh E H) (t : Type) [Fintype t] (E0 H0 : Finset (MvPolynomial t ℚ)) (θ0 : Basic E0 H0 ≃ₜ Basic E H) (m0 : IsModel E H E0 H0 θ0) :
    ∃ (t' : Type) (_ : Fintype t') (E1 H1 : Finset (MvPolynomial t' ℚ)) (θ : Basic E1 H1 ≃ₜ Basic E0 H0), IsModel E0 H0 E1 H1 θ ∧ ∀ i, Reg E1 H1 fun y => f i (θ0 (θ y)) := by
  let e := Fintype.equivFin I
  obtain ⟨t', i, E1, H1, θ, a, b⟩ := nh_fink _ (fun j => f (e.symm j)) (fun j => hf _) t E0 H0 θ0 m0
  exact ⟨t', i, E1, H1, θ, a, fun i => by simpa using b (e i)⟩

theorem nh_two {f g : Basic E H → ℝ} (hf : f ∈ Nh E H) (hg : g ∈ Nh E H) (t : Type) [Fintype t] (E0 H0 : Finset (MvPolynomial t ℚ)) (θ0 : Basic E0 H0 ≃ₜ Basic E H) (m0 : IsModel E H E0 H0 θ0) :
    ∃ (t' : Type) (_ : Fintype t') (E1 H1 : Finset (MvPolynomial t' ℚ)) (θ : Basic E1 H1 ≃ₜ Basic E0 H0), IsModel E0 H0 E1 H1 θ ∧ (Reg E1 H1 fun y => f (θ0 (θ y))) ∧ Reg E1 H1 fun y => g (θ0 (θ y)) := by
  obtain ⟨t', i, E1, H1, θ, a, b⟩ := nh_fin (f := fun b : Bool => if b then f else g) (by rintro (_ | _); exacts [hg, hf]) t E0 H0 θ0 m0
  exact ⟨t', i, E1, H1, θ, a, b true, b false⟩

theorem cd_fc (S : Set (s → ℝ)) : FunCls (CD S) :=
  ⟨fun _ h => ⟨continuous_const, _, DF.con h, fun _ => rfl⟩,
   fun _ ⟨c, a, a1, a2⟩ _ ⟨d, b, b1, b2⟩ => ⟨c.add d, _, a1.add b1, fun x => by simp only [a2, b2]⟩,
   fun _ ⟨c, a, a1, a2⟩ _ ⟨d, b, b1, b2⟩ => ⟨c.mul d, _, a1.mul b1, fun x => by simp only [a2, b2]⟩,
   fun _ ⟨c, a, a1, a2⟩ h => ⟨c.inv₀ h, _, a1.inv, fun x => by simp only [a2]⟩,
   fun _ ⟨c, a, a1, a2⟩ _ => ⟨c.sqrt, _, a1.sqrt, fun x => by simp only [a2]⟩⟩

theorem nh_add {f g : Basic E H → ℝ} (hf : f ∈ Nh E H) (hg : g ∈ Nh E H) : (fun y => f y + g y) ∈ Nh E H :=
  ⟨(cd_fc _).add _ hf.1 _ hg.1, fun t _ E0 H0 θ0 m0 => by
    obtain ⟨t', i, E1, H1, θ, a, b, c⟩ := nh_two hf hg t E0 H0 θ0 m0
    exact ⟨t', i, E1, H1, θ, a, b.add c⟩⟩

theorem nh_mul {f g : Basic E H → ℝ} (hf : f ∈ Nh E H) (hg : g ∈ Nh E H) : (fun y => f y * g y) ∈ Nh E H :=
  ⟨(cd_fc _).mul _ hf.1 _ hg.1, fun t _ E0 H0 θ0 m0 => by
    obtain ⟨t', i, E1, H1, θ, a, b, c⟩ := nh_two hf hg t E0 H0 θ0 m0
    exact ⟨t', i, E1, H1, θ, a, b.mul c⟩⟩

theorem nh_inv {f : Basic E H → ℝ} (hf : f ∈ Nh E H) (h0 : ∀ y, f y ≠ 0) : (fun y => (f y)⁻¹) ∈ Nh E H :=
  ⟨(cd_fc _).inv _ hf.1 h0, fun t _ E0 H0 θ0 m0 => by
    obtain ⟨t', i, E1, H1, θ, a, b⟩ := hf.2 t E0 H0 θ0 m0
    refine ⟨t', i, E1, H1, θ, a, ?_⟩
    have := Reg.div (Reg.const (E := E1) (H := H1) 1) b fun y => h0 _
    simpa only [Rat.cast_one, one_div] using this⟩

/-! ## Polynomials with coefficients that depend on y -/
/-- the polynomial with the coefficients a_0, .., a_d -/
noncomputable def pl (a : ℕ → ℝ) (d : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (d + 1), C (a j) * X ^ j

theorem pl_deg (a : ℕ → ℝ) (d : ℕ) : (pl a d).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hj; omega)

/-- the value of the k-th derivative -/
noncomputable def pe (a : ℕ → ℝ) (d k : ℕ) (z : ℝ) : ℝ := ∑ j ∈ Finset.range (d + 1), a j * ((j.descFactorial k : ℚ) : ℝ) * z ^ (j - k)

theorem pl_dv (a : ℕ → ℝ) (d k : ℕ) (z : ℝ) : (dv (pl a d) k).eval z = pe a d k z := by
  unfold dv pl pe
  rw [iterate_derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul]
  simp [mul_assoc]

theorem pl_tm {a : ℕ → ℝ} {d : ℕ} {e : ℕ → ℝ} {z : ℝ} : z ∈ Tm (pl a d) e d ↔ ∀ k, 1 ≤ k → k ≤ d → 0 < e k * pe a d k z := by
  simp only [Tm, Set.mem_ofPred_eq, pl_dv]

theorem pl_br {a : ℕ → ℝ} {d : ℕ} {e : ℕ → ℝ} {z : ℝ} : Br (pl a d) e d z = e 1 * pe a d 0 z + z + ∑ k ∈ Finset.Ico 1 d, -(e (k + 1) * (pe a d k z)⁻¹) := by
  have h := pl_dv a d 0 z
  unfold Br tr
  simp only [pl_dv]
  rw [← h]; rfl

theorem pe_df {k : Type} {a : ℕ → (k → ℝ) → ℝ} (ha : ∀ j, DF (a j)) (d m : ℕ) {z : (k → ℝ) → ℝ} (hz : DF z) : DF fun y => pe (fun j => a j y) d m (z y) := by
  have hp : ∀ n : ℕ, DF fun y => z y ^ n := fun n => by
    induction n with
    | zero => simpa using DF.rat (k := k) 1
    | succ n ih => simp only [pow_succ]; exact ih.mul hz
  exact DF.sum _ fun j => ((ha j).mul (DF.rat _)).mul (hp _)

theorem pe_reg {a : ℕ → Basic E H → ℝ} (ha : ∀ j, Reg E H (a j)) (d m : ℕ) {z : Basic E H → ℝ} (hz : Reg E H z) : Reg E H fun y => pe (fun j => a j y) d m (z y) := by
  have hp : ∀ n : ℕ, Reg E H fun y => z y ^ n := fun n => by
    induction n with
    | zero => simpa using Reg.const (E := E) (H := H) 1
    | succ n ih => simp only [pow_succ]; exact ih.mul hz
  exact Reg.sum _ fun j => ((ha j).mul (Reg.const _)).mul (hp _)

theorem pe_cont {Y : Type} [TopologicalSpace Y] {a : ℕ → Y → ℝ} (ha : ∀ j, Continuous (a j)) (d m : ℕ) {z : Y → ℝ} (hz : Continuous z) : Continuous fun y => pe (fun j => a j y) d m (z y) :=
  continuous_finsetSum _ fun j _ => ((ha j).mul continuous_const).mul (hz.pow _)

theorem pe_cg {a b : ℕ → ℝ} {d : ℕ} (h : ∀ j, j ≤ d → a j = b j) (k : ℕ) (z : ℝ) : pe a d k z = pe b d k z :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by have := Finset.mem_range.1 hj; omega)]

theorem sgn_df {k : Type} {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) (n : ℕ) : DF fun _ : k → ℝ => e n := by
  rcases he n with h | h <;> rw [h]
  · exact DF.con isAlgebraic_one
  · exact DF.con isAlgebraic_one.neg

theorem sgn_reg {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) (n : ℕ) : Reg E H fun _ => e n := by
  rcases he n with h | h <;> rw [h]
  · simpa using Reg.const (E := E) (H := H) 1
  · simpa using Reg.const (E := E) (H := H) (-1)

/-! ## The implicit function -/
/-- **THE ZERO OF THE BARRIER IS A FUNCTION OF THE CLASS** -/
theorem impl {d : ℕ} (d1 : 1 ≤ d) {e : ℕ → ℝ} (he : ∀ k, e k = 1 ∨ e k = -1) {a : ℕ → Basic E H → ℝ} (ha : ∀ j, a j ∈ Nh E H) (ne : ∀ y, (Tm (pl (fun j => a j y) d) e d).Nonempty) :
    ∃ h ∈ Nh E H, ∀ y, h y ∈ Tm (pl (fun j => a j y) d) e d ∧ Br (pl (fun j => a j y) d) e d (h y) = 0 := by
  classical
  have ex1 := fun y => br_root he (pl_deg (fun j => a j y) d) d1 (ne y)
  choose h h1 h2 using ex1
  have mono := fun (y : Basic E H) {u v : ℝ} (hu : u ∈ Tm (pl (fun j => a j y) d) e d) (hv : v ∈ Tm (pl (fun j => a j y) d) e d) (uv : u < v) => br_mono he (pl_deg _ d) d1 hu hv uv
  have ac : ∀ j, Continuous (a j) := fun j => (ha j).1.1
  -- a fixed point u near y0
  have loc : ∀ (y0 : Basic E H) (u : ℝ), u ∈ Tm (pl (fun j => a j y0) d) e d → (∀ᶠ y in 𝓝 y0, u ∈ Tm (pl (fun j => a j y) d) e d) ∧ ContinuousAt (fun y => Br (pl (fun j => a j y) d) e d u) y0 := fun y0 u hu => by
    have pc : ∀ k, Continuous fun y => pe (fun j => a j y) d k u := fun k => pe_cont ac d k continuous_const
    constructor
    · have : ∀ᶠ y in 𝓝 y0, ∀ k ∈ Finset.Icc 1 d, 0 < e k * pe (fun j => a j y) d k u := by
        rw [Filter.eventually_all_finset]
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact (continuous_const.mul (pc k)).continuousAt.eventually_const_lt (pl_tm.1 hu k hk.1 hk.2)
      exact this.mono fun y hy => pl_tm.2 fun k k1 kd => hy k (Finset.mem_Icc.2 ⟨k1, kd⟩)
    · simp only [pl_br]
      refine ((continuous_const.mul (pc 0)).continuousAt.add continuousAt_const).add (tendsto_finsetSum _ fun k hk => ?_)
      rw [Finset.mem_Ico] at hk
      refine (continuousAt_const.mul ((pc k).continuousAt.inv₀ fun q => ?_)).neg
      have := pl_tm.1 hu k hk.1 hk.2.le
      rw [q, mul_zero] at this; exact lt_irrefl _ this
  have hc : Continuous h := by
    refine continuous_iff_continuousAt.2 fun y0 => ?_
    have op := tm_open (pl (fun j => a j y0) d) e d
    refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
    · obtain ⟨u, ⟨u1, u2⟩, u3⟩ : ∃ u, u ∈ Set.Ioo l (h y0) ∧ u ∈ Tm (pl (fun j => a j y0) d) e d :=
        ((show ∀ᶠ u in 𝓝[<] h y0, u ∈ Set.Ioo l (h y0) from Ioo_mem_nhdsLT hl).and (mem_nhdsWithin_of_mem_nhds (op.mem_nhds (h1 y0).1))).exists
      obtain ⟨a1, a2⟩ := loc y0 u u3
      have b0 := mono y0 u3 (h1 y0).1 u2
      rw [(h1 y0).2] at b0
      filter_upwards [a1, a2.eventually_lt_const b0] with y c1 c2
      by_contra q
      have q' : h y ≤ l := not_lt.1 q
      have := mono y (h1 y).1 c1 (q'.trans_lt u1)
      rw [(h1 y).2] at this; exact lt_asymm this c2
    · obtain ⟨u, ⟨u1, u2⟩, u3⟩ : ∃ u, u ∈ Set.Ioo (h y0) l ∧ u ∈ Tm (pl (fun j => a j y0) d) e d :=
        ((show ∀ᶠ u in 𝓝[>] h y0, u ∈ Set.Ioo (h y0) l from Ioo_mem_nhdsGT hl).and (mem_nhdsWithin_of_mem_nhds (op.mem_nhds (h1 y0).1))).exists
      obtain ⟨a1, a2⟩ := loc y0 u u3
      have b0 := mono y0 (h1 y0).1 u3 u1
      rw [(h1 y0).2] at b0
      filter_upwards [a1, a2.eventually_const_lt b0] with y c1 c2
      by_contra q
      have q' : l ≤ h y := not_lt.1 q
      have := mono y c1 (h1 y).1 (u2.trans_le q')
      rw [(h1 y).2] at this; exact lt_asymm this c2
  -- semialgebraic
  have hd : ∃ h' : (s → ℝ) → ℝ, DF h' ∧ ∀ y : Basic E H, h' y.1 = h y := by
    choose a' a1 a2 using fun j => (ha j).1.2
    refine grf_df (dn_to ?_)
    have z : DF fun w : s ⊕ Unit → ℝ => w (.inr ()) := DF.crd _
    have pd := fun k => pe_df (k := s ⊕ Unit) (a := fun j w => a' j fun i => w (.inl i)) (fun j => (a1 j).sub' Sum.inl) d k z
    have q1 : Dn fun w : s ⊕ Unit → ℝ => ∀ k : Fin (d + 1), 1 ≤ k.1 → ((0 : ℚ) : ℝ) < e k * pe (fun j => a' j fun i => w (.inl i)) d k (w (.inr ())) :=
      Dn.fin fun k => (Dn.triv _).imp (Dn.lt (DF.rat 0) ((sgn_df he _).mul (pd _)))
    have q2 : Dn fun w : s ⊕ Unit → ℝ => e 1 * pe (fun j => a' j fun i => w (.inl i)) d 0 (w (.inr ())) + w (.inr ()) + ∑ k ∈ Finset.Ico 1 d, ((0 : ℚ) - (e (k + 1) * (pe (fun j => a' j fun i => w (.inl i)) d k (w (.inr ())))⁻¹) : ℝ) = (0 : ℚ) :=
      Dn.eq ((((sgn_df he 1).mul (pd 0)).add z).add (DF.sum _ fun k => (DF.rat 0).sub ((sgn_df he (k + 1)).mul (pd k).inv))) (DF.rat 0)
    refine ((((basic_dn E H).sub Sum.inl).and q1).and q2).congr fun w => ?_
    simp only [Rat.cast_zero, zero_sub]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨c1, c2⟩ := h1 y
      rw [pl_tm] at c1; rw [pl_br] at c2
      simp only [Sum.elim_inl, Sum.elim_inr, a2]
      exact ⟨⟨y.2, fun k k1 => c1 k k1 (by omega)⟩, c2⟩
    · rintro ⟨⟨c0, c1⟩, c2⟩
      refine ⟨⟨_, c0⟩, ?_⟩
      have e2 : ∀ j, a' j (fun i => w (.inl i)) = a j ⟨_, c0⟩ := fun j => a2 j ⟨_, c0⟩
      simp only [e2] at c1 c2
      have := h2 ⟨_, c0⟩ (w (.inr ())) ⟨pl_tm.2 fun k k1 kd => c1 ⟨k, by omega⟩ k1, by rw [pl_br]; exact c2⟩
      funext i; rcases i with i | i
      · rfl
      · exact this
  refine ⟨h, ⟨⟨hc, hd⟩, fun t _ E0 H0 θ0 m0 => ?_⟩, h1⟩
  -- the model
  obtain ⟨t1, _, E1, H1, θ1, m1, r1⟩ := nh_fin (I := Fin (d + 1)) (f := fun j => a j) (fun j => ha j) t E0 H0 θ0 m0
  let b : ℕ → Basic E1 H1 → ℝ := fun j y => if j ≤ d then a j (θ0 (θ1 y)) else 0
  have br : ∀ j, Reg E1 H1 (b j) := fun j => by
    by_cases q : j ≤ d
    · simp only [b, ite_eq_left q]; exact r1 ⟨j, by omega⟩
    · simp only [b, ite_eq_right q]; simpa using Reg.const (E := E1) (H := H1) 0
  have ab : ∀ y k z, pe (fun j => a j (θ0 (θ1 y))) d k z = pe (fun j => b j y) d k z := fun y k z => pe_cg (fun j hj => by simp only [b, ite_eq_left hj]) k z
  -- the functions of (y, z)
  let U : Finset (MvPolynomial (Option t1) ℚ) := E1.image (MvPolynomial.rename some)
  let W : Finset (MvPolynomial (Option t1) ℚ) := H1.image (MvPolynomial.rename some)
  have mem : ∀ w, w ∈ Basic U W ↔ (fun i => w (some i)) ∈ Basic E1 H1 := fun w => by
    simp only [U, W, Basic, Set.mem_ofPred_eq, Finset.forall_mem_image, ev_ren]
  have up : ∀ {f : Basic E1 H1 → ℝ}, Reg E1 H1 f → Reg U W fun w => f ⟨_, (mem w.1).1 w.2⟩ := fun {f} ⟨p, q, h⟩ =>
    ⟨MvPolynomial.rename some p, MvPolynomial.rename some q, fun w => by rw [ev_ren, ev_ren]; exact h ⟨_, (mem w.1).1 w.2⟩⟩
  have zr : Reg U W fun w => w.1 none := Reg.coord none
  have pr : ∀ k, Reg U W fun w => e k * pe (fun j => b j ⟨_, (mem w.1).1 w.2⟩) d k (w.1 none) := fun k => (sgn_reg he k).mul (pe_reg (fun j => up (br j)) d k zr)
  choose p q pq using pr
  let B : Finset (MvPolynomial (Option t1) ℚ) := (Finset.Icc 1 d).image fun k => p k * q k
  have sub : ∀ {w}, w ∈ Basic U (W ∪ B) → w ∈ Basic U W := fun {w} hw => ⟨hw.1, fun f hf => hw.2 f (Finset.mem_union_left _ hf)⟩
  have res : ∀ {f : Basic U W → ℝ}, Reg U W f → Reg U (W ∪ B) fun w => f ⟨w.1, sub w.2⟩ := fun {f} ⟨p, q, h⟩ => ⟨p, q, fun w => h ⟨w.1, sub w.2⟩⟩
  have sg : ∀ (w : Basic U W) k, 0 < ev w.1 (p k * q k) ↔ 0 < e k * pe (fun j => b j ⟨_, (mem w.1).1 w.2⟩) d k (w.1 none) := fun w k => by
    obtain ⟨c1, c2⟩ := pq k w
    beta_reduce at c2
    rw [c2]
    have : ev w.1 (p k * q k) = ev w.1 (p k) * ev w.1 (q k) := by simp [ev]
    rw [this, mul_pos_iff, div_pos_iff]
  have sB : ∀ (w : Basic U (W ∪ B)) k, 1 ≤ k → k ≤ d → 0 < e k * pe (fun j => b j ⟨_, (mem w.1).1 (sub w.2)⟩) d k (w.1 none) := fun w k k1 kd =>
    (sg ⟨w.1, sub w.2⟩ k).1 (w.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨k1, kd⟩))))
  have Gr : Reg U (W ∪ B) fun w => e 1 * pe (fun j => b j ⟨_, (mem w.1).1 (sub w.2)⟩) d 0 (w.1 none) + w.1 none + ∑ k ∈ Finset.Ico 1 d, -(e (k + 1) * (pe (fun j => b j ⟨_, (mem w.1).1 (sub w.2)⟩) d k (w.1 none))⁻¹) := by
    have pb := fun k => res (pe_reg (fun j => up (br j)) d k zr)
    have tk : ∀ k, Reg U (W ∪ B) fun w => if k ∈ Finset.Ico 1 d then -(e (k + 1) * (pe (fun j => b j ⟨_, (mem w.1).1 (sub w.2)⟩) d k (w.1 none))⁻¹) else 0 := fun k => by
      by_cases hk : k ∈ Finset.Ico 1 d
      · simp only [ite_eq_left hk]
        rw [Finset.mem_Ico] at hk
        have := (Reg.div (sgn_reg he (k + 1)) (pb k) fun w h0 => by
          have := sB w k hk.1 hk.2.le
          rw [h0, mul_zero] at this; exact lt_irrefl _ this).neg
        simpa only [div_eq_mul_inv] using this
      · simp only [ite_eq_right hk]; simpa using Reg.const (E := U) (H := W ∪ B) 0
    have := (((sgn_reg he 1).mul (pb 0)).add (res zr)).add (Reg.sum (Finset.Ico 1 d) tk)
    refine (congrArg (Reg U (W ∪ B)) (funext fun w => ?_)).mp this
    congr 1
    exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
  obtain ⟨P, Q, hPQ⟩ := Gr
  have mem' : ∀ (y : Basic E1 H1) (z : ℝ), ex y.1 z ∈ Basic U W := fun y z => (mem _).2 y.2
  obtain ⟨E2, H2, θ2, m2, r2, -⟩ := ext_step E1 H1 (g := fun y => h (θ0 (θ1 y))) (hc.comp (θ0.continuous.comp θ1.continuous)) {P} B (fun y z => by
    have t1 : (∀ f ∈ B, 0 < ev (ex y.1 z) f) ↔ z ∈ Tm (pl (fun j => a j (θ0 (θ1 y))) d) e d := by
      rw [pl_tm]
      simp only [B, Finset.forall_mem_image, Finset.mem_Icc, and_imp, ab]
      exact forall_congr' fun k => imp_congr Iff.rfl (imp_congr Iff.rfl (sg ⟨ex y.1 z, mem' y z⟩ k))
    have t2 : (∀ f ∈ B, 0 < ev (ex y.1 z) f) → (ev (ex y.1 z) P = 0 ↔ Br (pl (fun j => a j (θ0 (θ1 y))) d) e d z = 0) := fun hB => by
      have hw : ex y.1 z ∈ Basic U (W ∪ B) := ⟨(mem' y z).1, fun f hf => (Finset.mem_union.1 hf).elim ((mem' y z).2 f) (hB f)⟩
      obtain ⟨c1, c2⟩ := hPQ ⟨_, hw⟩
      rw [pl_br]
      simp only [ab]
      have c3 : _ = ev (ex y.1 z) P / ev (ex y.1 z) Q := c2
      refine Iff.trans ?_ (Eq.congr_left c3.symm)
      rw [div_eq_zero_iff]; exact ⟨.inl, fun o => o.resolve_right c1⟩
    simp only [Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨c1, c2⟩
      exact h2 _ z ⟨t1.1 c2, (t2 c2).1 c1⟩
    · rintro rfl
      have c2 := t1.2 (h1 (θ0 (θ1 y))).1
      exact ⟨(t2 c2).2 (h1 _).2, c2⟩)
  exact ⟨Option t1, inferInstance, E2, H2, θ2.trans θ1, isM_trans m1 m2, r2⟩

end PT4.Cx
