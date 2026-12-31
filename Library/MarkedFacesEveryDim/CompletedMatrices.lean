/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.Main
public import Library.TwoPolygonsJointAll.StepNumber

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A path of lists of independent vectors is completed to a path of invertible matrices (`liftN`).

P(z) is the projection of R^N off the columns of H(z). Its entries are continuous semialgebraic and at most 1. By the step theorem (`osc_steps`) there are ONE number n and times 0 = w_0(z) <= .. <= w_n(z) = t such that each entry of P changes by at most 1/(N+1) from one time to the next (`meshN`). If P x = x and P' x = 0 for two such neighbours, then x = (P - P') x and the largest entry of x is at most N/(N+1) of itself, so x = 0. Let B be a constant invertible matrix with the first columns H(0) and unit vectors after them. The product W = P(w_n) .. P(w_0) B loses nothing on the last N - d - 1 columns. So (H | the last columns of W) is invertible. At t = 0 all factors are the constant projection.

Notes on the statements. S is semialgebraic, with real algebraic coefficients; it need not be closed, bounded or connected. `CDT S` is the class of the continuous semialgebraic functions on [0,1] x S.

=== STATEMENTS
* `cdt_re`: a change of the time in a function on [0,1] x S
* `cls_minv`: the entries of the inverse matrix are in the class
* `ext_un`: independent vectors and some unit vectors are a basis
* `meshN`: one number of steps with a small change in each step
* `Pj`, `gram`, `pj_H`, `pj_ker`, `pj_sy`, `pj_id`, `pj_bd`, `near_z`, `pj_cls`: the projection off the columns
* `liftN`: the completion
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PT4.Mln
open PT4.Dm PT4.Jc PT4.Jl

variable {k : Type} [Finite k] {S : Set (k → ℝ)}

theorem cdt_re {f : I × S → ℝ} (hf : f ∈ CDT S) {w : I × S → I} (hw : (fun z => (w z : ℝ)) ∈ CDT S) : (fun z => f (w z, z.2)) ∈ CDT S := by
  obtain ⟨c, f', d, e⟩ := hf
  obtain ⟨c', w', d', e'⟩ := hw
  refine ⟨c.comp ((continuous_induced_rng.2 c').prodMk continuous_snd), fun z => f' (Sum.elim (fun i => z (.inl i)) fun _ => w' z), ?_, fun x => ?_⟩
  · exact (d.comp (f := fun i z => (Sum.elim (fun i => z (.inl i)) (fun _ => w' z) : k ⊕ Unit → ℝ) i) fun i => by
      rcases i with i | i
      · exact DF.crd _
      · exact d')
  · show f' (Sum.elim (fun i => x.2.1 i) fun _ => w' (Sum.elim x.2.1 fun _ => (x.1 : ℝ))) = f (w x, x.2)
    rw [e' x]; exact e (w x, x.2)

end PT4.Mln

namespace PT4.Jk
open PT4.Jc PT4.Jl PT4.Dm

theorem cls_minv {X ι : Type} [Fintype ι] [DecidableEq ι] {F : Set (X → ℝ)} (hF : FunCls F) {M : X → Matrix ι ι ℝ} (h : ∀ i j, (fun y => M y i j) ∈ F) (h0 : ∀ y, (M y).det ≠ 0) (i j : ι) : (fun y => (M y)⁻¹ i j) ∈ F := by
  have e : (fun y => (M y)⁻¹ i j) = fun y => ((M y).det)⁻¹ * ((M y).updateRow j (Pi.single i 1)).det := funext fun y => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  rw [e]
  refine hF.mul _ (hF.inv _ (cls_det hF h) h0) _ (cls_det hF fun a b => ?_)
  by_cases q : a = j
  · subst q
    simp only [updateRow_self]
    by_cases q' : b = i
    · subst q'; simpa using cls_one hF
    · simpa [Pi.single_apply, q'] using cls_zero hF
  · simp only [updateRow_ne q]; exact h a b

end PT4.Jk

namespace PT4.Dx
open PT4.Dm PT4.Jc PT4.Jl
open PT4.Mln (cdt_re)

/-- independent vectors go into a basis by unit vectors -/
theorem ext_un : ∀ {N : ℕ} (k m : ℕ) (_ : m + k = N) (hm : m ≤ N) (v : Fin m → Fin N → ℝ), LinearIndependent ℝ v → ∃ w : Fin N → Fin N → ℝ, LinearIndependent ℝ w ∧ (∀ n : Fin m, w (Fin.castLE hm n) = v n) ∧ ∀ i : Fin N, m ≤ i.1 → ∃ a, w i = Pi.single a 1
  | N, 0, m, h, hm, v, l => by simp only [Nat.add_zero] at h; subst h; exact ⟨v, l, fun n => rfl, fun i hi => absurd i.2 (not_lt.2 hi)⟩
  | N, k + 1, m, h, hm, v, l => by
    obtain ⟨a, ha⟩ : ∃ a : Fin N, (Pi.single a 1 : Fin N → ℝ) ∉ Submodule.span ℝ (Set.range v) := by
      by_contra q; push Not at q
      have top : Submodule.span ℝ (Set.range v) = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin N)).span_eq, Submodule.span_le]
        rintro _ ⟨a, rfl⟩; rw [Pi.basisFun_apply]; exact q a
      have r := finrank_span_eq_card l
      rw [top, finrank_top, finrank_fin_fun, Fintype.card_fin] at r; omega
    have hx : LinearIndependent ℝ (Fin.snoc v (Pi.single a 1) : Fin (m + 1) → Fin N → ℝ) := linearIndependent_finSnoc.2 ⟨l, ha⟩
    obtain ⟨w, w1, w2, w3⟩ := ext_un k (m + 1) (by omega) (by omega) _ hx
    refine ⟨w, w1, fun n => ?_, fun i hi => ?_⟩
    · have := w2 n.castSucc
      rw [Fin.snoc_castSucc] at this; exact this
    · rcases hi.eq_or_lt with h' | h'
      · have := w2 (Fin.last m)
        rw [Fin.snoc_last] at this
        exact ⟨a, by rw [← this]; congr 1; exact Fin.ext h'.symm⟩
      · exact w3 i h'

section
variable {k : Type} [Finite k] {S : Set (k → ℝ)}

/-- **a mesh with a number of steps that does not depend on the point** -/
theorem meshN (hS : Dn fun y => y ∈ S) {ι : Type} [Fintype ι] {f : ι → I × S → ℝ} (hf : ∀ e, f e ∈ CDT S) (bd : ∀ e z, |f e z| ≤ 1) {ε : ℚ} (e0 : 0 < ε) :
    ∃ (m : ℕ) (w : ℕ → I × S → I), (∀ i, (fun z => (w i z : ℝ)) ∈ CDT S) ∧ (∀ z, w 0 z = 0) ∧ (∀ z, w m z = z.1) ∧ (∀ i y, w i (0, y) = 0) ∧ ∀ i < m, ∀ z e, |f e (w (i + 1) z, z.2) - f e (w i z, z.2)| ≤ 2 * ε := by
  classical
  choose fc f' fd fe using hf
  let S' : Set (k ⊕ Unit → ℝ) := {x | (fun i => x (.inl i)) ∈ S ∧ 0 ≤ x (.inr ()) ∧ x (.inr ()) ≤ 1}
  have hS' : Dn fun x => x ∈ S' := by
    have z0 := DF.rat (k := k ⊕ Unit) 0
    have z1 := DF.rat (k := k ⊕ Unit) 1
    simp only [Rat.cast_zero, Rat.cast_one] at z0 z1
    exact (hS.sub (Sum.inl : k → k ⊕ Unit)).and ((Dn.le z0 (DF.crd _)).and (Dn.le (DF.crd _) z1))
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have cl0 : ∀ t, 0 ≤ cl t := fun t => le_max_left _ _
  have cl1 : ∀ t, cl t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have clv : ∀ t, 0 ≤ t → t ≤ 1 → cl t = t := fun t a b => by simp only [cl]; rw [min_eq_right b, max_eq_right a]
  let G : ι → ((k ⊕ Unit) ⊕ Unit → ℝ) → ℝ := fun e z => max (-1) (min 1 (f' e (Sum.elim (fun i => z (Sum.inl (Sum.inl i))) fun _ => cl (z (Sum.inr ())) * z (Sum.inl (Sum.inr ())))))
  have r0 := DF.rat (k := (k ⊕ Unit) ⊕ Unit) 0
  have r1 := DF.rat (k := (k ⊕ Unit) ⊕ Unit) 1
  have r2 := DF.rat (k := (k ⊕ Unit) ⊕ Unit) (-1)
  simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg] at r0 r1 r2
  have Gd : ∀ e, DF (G e) := fun e => by
    refine r2.max (r1.min ((fd e).comp (f := fun i z => (Sum.elim (fun i => z (Sum.inl (Sum.inl i))) (fun _ => cl (z (Sum.inr ())) * z (Sum.inl (Sum.inr ()))) : k ⊕ Unit → ℝ) i) fun i => ?_))
    rcases i with i | i
    · exact DF.crd _
    · exact (r0.max (r1.min (DF.crd _))).mul (DF.crd _)
  have Gb : ∀ e z, |G e z| ≤ 1 := fun e z => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let ba : S' → S := fun x => ⟨_, x.2.1⟩
  let pa : S' × ℝ → I := fun p => ⟨cl p.2 * p.1.1 (.inr ()), mul_nonneg (cl0 _) p.1.2.2.1, mul_le_one₀ (cl1 _) p.1.2.2.1 p.1.2.2.2⟩
  have Gv : ∀ e (p : S' × ℝ), cu G S' e p.1 p.2 = f e (pa p, ba p.1) := fun e p => by
    show max (-1) (min 1 (f' e (Sum.elim (fun i => p.1.1 (.inl i)) fun _ => cl p.2 * p.1.1 (.inr ())))) = _
    have a := fe e (pa p, ba p.1)
    have b := abs_le.1 (bd e (pa p, ba p.1))
    rw [show f' e (Sum.elim (fun i => p.1.1 (.inl i)) fun _ => cl p.2 * p.1.1 (.inr ())) = _ from a, min_eq_right b.2, max_eq_right b.1]
  have Gc : ∀ e, Continuous fun p : S' × ℝ => cu G S' e p.1 p.2 := fun e => by
    have : (fun p : S' × ℝ => cu G S' e p.1 p.2) = fun p => f e (pa p, ba p.1) := funext (Gv e)
    rw [this]
    have cba : Continuous ba := Continuous.subtype_mk (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val : Continuous fun x : S' => fun i : k => x.1 (Sum.inl i)) _
    have cpa : Continuous pa := Continuous.subtype_mk ((continuous_const.max (continuous_const.min continuous_snd)).mul ((continuous_apply (Sum.inr ())).comp (continuous_subtype_val.comp continuous_fst))) _
    exact (fc e).comp (cpa.prodMk (cba.comp continuous_fst))
  obtain ⟨m, u, u1, u2, u3, u4, u5, u6⟩ := osc_steps hS' Gd Gb Gc e0
  let up : I × S → S' := fun z => ⟨Sum.elim z.2.1 fun _ => (z.1 : ℝ), z.2.2, z.1.2.1, z.1.2.2⟩
  have cup : Continuous up := Continuous.subtype_mk (continuous_pi fun i => by
    rcases i with i | i
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_subtype_val.comp continuous_fst) _
  refine ⟨m, fun i z => ⟨u i (up z) * z.1, mul_nonneg (u3 i _).1 z.1.2.1, mul_le_one₀ (u3 i _).2 z.1.2.1 z.1.2.2⟩, fun i => ?_, fun z => ?_, fun z => ?_, fun i y => ?_, fun i hi z e => ?_⟩
  · obtain ⟨u', d, e⟩ := u2 i
    exact ⟨((u1 i).comp cup).mul (continuous_subtype_val.comp continuous_fst), fun x => u' x * x (.inr ()), d.mul (DF.crd _), fun x => congrArg (· * (x.1 : ℝ)) (e (up x))⟩
  · exact Subtype.ext (by show u 0 _ * _ = 0; rw [u4, zero_mul])
  · exact Subtype.ext (by show u m _ * _ = _; rw [u5, one_mul])
  · exact Subtype.ext (by show _ * ((0 : I) : ℝ) = 0; rw [Set.Icc.coe_zero, mul_zero])
  · have a := u6 i hi (up z)
    have b : |cu G S' e (up z) (u (i + 1) (up z)) - cu G S' e (up z) (u i (up z))| ≤ Jm (cu G S') (up z) (u i (up z)) (u (i + 1) (up z)) :=
      Finset.single_le_sum (f := fun e => |cu G S' e (up z) (u (i + 1) (up z)) - cu G S' e (up z) (u i (up z))|) (fun e _ => abs_nonneg _) (Finset.mem_univ e)
    have v : ∀ i, cu G S' e (up z) (u i (up z)) = f e (⟨u i (up z) * z.1, mul_nonneg (u3 i _).1 z.1.2.1, mul_le_one₀ (u3 i _).2 z.1.2.1 z.1.2.2⟩, z.2) := fun i => by
      rw [Gv e (up z, u i (up z))]
      congr 1
      refine Prod.ext (Subtype.ext ?_) rfl
      show cl (u i (up z)) * _ = _; rw [clv _ (u3 i _).1 (u3 i _).2]; rfl
    rw [v, v] at b
    refine b.trans a

section pj
variable {N d : ℕ}

/-- the projection off the columns -/
noncomputable def Pj (H : Matrix (Fin N) (Fin (d + 1)) ℝ) : Matrix (Fin N) (Fin N) ℝ := 1 - H * (Hᵀ * H)⁻¹ * Hᵀ

theorem gram {H : Matrix (Fin N) (Fin (d + 1)) ℝ} (h : LinearIndependent ℝ fun n a => H a n) : (Hᵀ * H).det ≠ 0 := by
  intro q
  obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  have : (H *ᵥ u) ⬝ᵥ (H *ᵥ u) = 0 := by
    rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, dotProduct_comm, hu, zero_dotProduct]
  have h0 := dotProduct_self_eq_zero.1 this
  exact u0 ((Matrix.mulVec_injective_iff.2 h) (by rw [h0, mulVec_zero]))

theorem pj_H {H : Matrix (Fin N) (Fin (d + 1)) ℝ} (h : (Hᵀ * H).det ≠ 0) : Pj H * H = 0 := by
  unfold Pj; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, Matrix.mul_one, sub_self]

theorem pj_ker {H : Matrix (Fin N) (Fin (d + 1)) ℝ} {w : Fin N → ℝ} (q : Pj H *ᵥ w = 0) : ∃ u, w = H *ᵥ u := by
  refine ⟨((Hᵀ * H)⁻¹ * Hᵀ) *ᵥ w, ?_⟩
  unfold Pj at q
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at q
  rw [mulVec_mulVec, ← Matrix.mul_assoc]; exact q

theorem pj_sy (H : Matrix (Fin N) (Fin (d + 1)) ℝ) : (Pj H)ᵀ = Pj H := by
  unfold Pj
  rw [transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem pj_id {H : Matrix (Fin N) (Fin (d + 1)) ℝ} (h : (Hᵀ * H).det ≠ 0) : Pj H * Pj H = Pj H := by
  conv_lhs => rhs; unfold Pj
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pj_H h, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

theorem pj_bd {H : Matrix (Fin N) (Fin (d + 1)) ℝ} (h : (Hᵀ * H).det ≠ 0) (a b) : |Pj H a b| ≤ 1 := by
  have s : ∀ a b, Pj H a b = Pj H b a := fun a b => congrFun (congrFun (pj_sy H) b) a
  have e : Pj H a a = ∑ b, Pj H a b * Pj H a b := by
    conv_lhs => rw [← pj_id h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [s c a]
  have l : ∀ b, Pj H a b * Pj H a b ≤ Pj H a a := fun b => by
    rw [e]; exact Finset.single_le_sum (f := fun b => Pj H a b * Pj H a b) (fun b _ => mul_self_nonneg _) (Finset.mem_univ b)
  have a1 := l a; have a2 := l b
  have : Pj H a a ≤ 1 := by by_contra c; push Not at c; nlinarith
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- two near projections -/
theorem near_z (a0 : Fin N) {Q Q' : Matrix (Fin N) (Fin N) ℝ} (h : ∀ a b, |Q' a b - Q a b| ≤ 1 / (N + 1)) {w : Fin N → ℝ} (h0 : Q *ᵥ w = 0) (h1 : Q' *ᵥ w = w) : w = 0 := by
  obtain ⟨a, -, mx⟩ := Finset.univ.exists_max_image (fun a => |w a|) ⟨a0, Finset.mem_univ _⟩
  have e : w a = ∑ b, (Q' a b - Q a b) * w b := by
    have a0 := congrFun h0 a; have a1 := congrFun h1 a
    simp only [mulVec, dotProduct, Pi.zero_apply] at a0 a1
    simp only [sub_mul, Finset.sum_sub_distrib]; rw [a0, a1, sub_zero]
  have b : |w a| ≤ ∑ _b : Fin N, 1 / ((N : ℝ) + 1) * |w a| := by
    conv_lhs => rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul]; exact mul_le_mul (h a b) (mx b (Finset.mem_univ b)) (abs_nonneg _) (by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  have z : |w a| ≤ 0 := by
    have n0 : (0 : ℝ) < N + 1 := by positivity
    have e : (N : ℝ) * (1 / ((N : ℝ) + 1) * |w a|) * (N + 1) = N * |w a| := by field_simp
    have := mul_le_mul_of_nonneg_right b n0.le
    rw [e] at this; linarith
  exact funext fun b => abs_eq_zero.1 (le_antisymm ((mx b (Finset.mem_univ b)).trans z) (abs_nonneg _))

theorem pj_cls {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) {H : X → Matrix (Fin N) (Fin (d + 1)) ℝ} (h : ∀ a n, (fun x => H x a n) ∈ F) (h0 : ∀ x, ((H x)ᵀ * H x).det ≠ 0) (a b) : (fun x => Pj (H x) a b) ∈ F := by
  have m1 : ∀ i j, (fun x => ((H x)ᵀ * H x) i j) ∈ F := fun i j => PT4.Mf.cls_sum hF Finset.univ (fun c x => H x c i * H x c j) fun c => hF.mul _ (h c i) _ (h c j)
  have m2 := PT4.Jk.cls_minv hF m1 h0
  have m3 : ∀ a j, (fun x => (H x * ((H x)ᵀ * H x)⁻¹) a j) ∈ F := fun a j => PT4.Mf.cls_sum hF Finset.univ (fun c x => H x a c * ((H x)ᵀ * H x)⁻¹ c j) fun c => hF.mul _ (h a c) _ (m2 c j)
  have m4 : (fun x => (H x * ((H x)ᵀ * H x)⁻¹ * (H x)ᵀ) a b) ∈ F := PT4.Mf.cls_sum hF Finset.univ (fun c x => (H x * ((H x)ᵀ * H x)⁻¹) a c * H x b c) fun c => hF.mul _ (m3 a c) _ (h b c)
  refine cls_sub hF ?_ m4
  show (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ) a b) ∈ F
  rw [Matrix.one_apply]; split_ifs
  exacts [cls_one hF, cls_zero hF]

/-- the product of the projections -/
noncomputable def Prw (H : I × S → Matrix (Fin N) (Fin (d + 1)) ℝ) (w : ℕ → I × S → I) (z : I × S) : ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | n + 1 => Pj (H (w n z, z.2)) * Prw H w z n

/-- **THE LIFT, EVERY S** -/
theorem liftN (hS : Dn fun y => y ∈ S) (hd : d + 1 ≤ N) {H : I × S → Matrix (Fin N) (Fin (d + 1)) ℝ} (hc : ∀ a n, (fun z => H z a n) ∈ CDT S) (li : ∀ z, LinearIndependent ℝ fun n a => H z a n) {K : Matrix (Fin N) (Fin (d + 1)) ℝ} (hK : ∀ y, H (0, y) = K) (yy : S) :
    ∃ (M : I × S → Matrix (Fin N) (Fin N) ℝ) (M0 : Matrix (Fin N) (Fin N) ℝ), (∀ a m, (fun z => M z a m) ∈ CDT S) ∧ (∀ z, (M z).det ≠ 0) ∧ (∀ z a (n : Fin (d + 1)), M z a (Fin.castLE hd n) = H z a n) ∧ ∀ y, M (0, y) = M0 := by
  classical
  have hG := cdt_cls S
  have h0 : ∀ z, ((H z)ᵀ * H z).det ≠ 0 := fun z => gram (li z)
  have qc := fun a b => pj_cls hG hc h0 a b
  obtain ⟨n, w, w1, w2, w3, w4, w5⟩ := meshN hS (f := fun (e : Fin N × Fin N) z => Pj (H z) e.1 e.2) (fun e => qc e.1 e.2) (fun e z => pj_bd (h0 z) _ _) (ε := 1 / (2 * (N + 1))) (by positivity)
  -- a constant basis
  have liK : LinearIndependent ℝ fun n a => K a n := by rw [← hK yy]; exact li _
  obtain ⟨B, hB, hBK, Br⟩ : ∃ B : Matrix (Fin N) (Fin N) ℝ, B.det ≠ 0 ∧ (∀ a (n : Fin (d + 1)), B a (Fin.castLE hd n) = K a n) ∧ ∀ a (m : Fin N), d + 1 ≤ m.1 → B a m = 0 ∨ B a m = 1 := by
    obtain ⟨w, hw, e, u⟩ := ext_un (N - (d + 1)) (d + 1) (by omega) hd (fun n a => K a n) liK
    refine ⟨fun a n => w n a, fun q => ?_, fun a m => congrFun (e m) a, fun a m hm => ?_⟩
    swap
    · obtain ⟨b, hb⟩ := u m hm
      show w m a = 0 ∨ w m a = 1
      rw [hb, Pi.single_apply]; split_ifs <;> simp
    have : IsUnit (Matrix.of fun a n => w n a) := Matrix.linearIndependent_col_iff_isUnit.1 hw
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero q
  let W : I × S → Matrix (Fin N) (Fin N) ℝ := fun z => Prw H w z (n + 1) * B
  have Pc : ∀ k a b, (fun z => Prw H w z k a b) ∈ CDT S := fun k => by
    induction k with
    | zero =>
      intro a b
      show (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ) a b) ∈ CDT S
      rw [Matrix.one_apply]; split_ifs
      exacts [cls_one hG, cls_zero hG]
    | succ k ih => exact fun a b => PT4.Mf.cls_sum hG Finset.univ (fun c z => Pj (H (w k z, z.2)) a c * Prw H w z k c b) fun c => hG.mul _ (cdt_re (qc a c) (w1 k)) _ (ih c b)
  have down : ∀ (z : I × S) (x : Fin N → ℝ) (k : ℕ), k ≤ n → Prw H w z (k + 1) *ᵥ x = 0 → Prw H w z 1 *ᵥ x = 0 := fun z x k => by
    induction k with
    | zero => exact fun _ => id
    | succ k ih =>
      intro hk q
      refine ih (by omega) (near_z ⟨0, by omega⟩ (Q := Pj (H (w (k + 1) z, z.2))) (Q' := Pj (H (w k z, z.2))) (fun a b => ?_) ?_ ?_)
      · rw [abs_sub_comm]; refine (w5 k (by omega) z (a, b)).trans (le_of_eq ?_); push_cast; field_simp
      · rw [mulVec_mulVec]; exact q
      · show _ *ᵥ ((Pj (H (w k z, z.2)) * Prw H w z k) *ᵥ x) = (Pj (H (w k z, z.2)) * Prw H w z k) *ᵥ x
        rw [mulVec_mulVec, ← Matrix.mul_assoc, pj_id (h0 _)]
  have idm : ∀ z, Pj (H z) * W z = W z := fun z => by
    have e : W z = Pj (H z) * (Prw H w z n * B) := by
      show (Pj (H (w n z, z.2)) * Prw H w z n) * B = _
      rw [w3, Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc, pj_id (h0 z)]
  let M : I × S → Matrix (Fin N) (Fin N) ℝ := fun z a m => if h : m.1 < d + 1 then H z a ⟨m.1, h⟩ else W z a m
  let ex : (Fin (d + 1) → ℝ) → Fin N → ℝ := fun u m => if h : m.1 < d + 1 then u ⟨m.1, h⟩ else 0
  have exs : ∀ (P : Matrix (Fin N) (Fin N) ℝ) (P' : Matrix (Fin N) (Fin (d + 1)) ℝ), (∀ a (m : Fin (d + 1)), P a (Fin.castLE hd m) = P' a m) → ∀ u, P *ᵥ ex u = P' *ᵥ u := fun P P' hP u => by
    funext a
    show ∑ m, P a m * ex u m = ∑ m, P' a m * u m
    have inj : Function.Injective (Fin.castLE hd) := Fin.castLE_injective hd
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hd))) fun m _ hm => ?_, Finset.sum_image fun a _ b _ h => inj h]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [hP]; congr 1; exact dite_eq_left m.2
    · have : ¬ m.1 < d + 1 := fun h => hm (Finset.mem_image.2 ⟨⟨m.1, h⟩, Finset.mem_univ _, rfl⟩)
      simp only [ex]; rw [dite_eq_right this, mul_zero]
  have Mc : ∀ a m, (fun z => M z a m) ∈ CDT S := fun a m => by
    by_cases h : m.1 < d + 1
    · have : (fun z => M z a m) = fun z => H z a ⟨m.1, h⟩ := funext fun z => dite_eq_left h
      rw [this]; exact hc _ _
    · have : (fun z => M z a m) = fun z => W z a m := funext fun z => dite_eq_right h
      rw [this]; exact PT4.Mf.cls_sum hG Finset.univ (fun c z => Prw H w z (n + 1) a c * B c m) fun c => hG.mul _ (Pc _ a c) _ (by
        show (fun _ => B c m) ∈ CDT S
        rcases Br c m (not_lt.1 h) with e | e
        · rw [e]; exact cls_zero hG
        · rw [e]; exact cls_one hG)
  refine ⟨M, M (0, yy), Mc, fun z q => ?_, fun z a m => dite_eq_left m.2, fun y => ?_⟩
  · obtain ⟨c, c0, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
    let u : Fin (d + 1) → ℝ := fun m => c (Fin.castLE hd m)
    let c' : Fin N → ℝ := fun m => if m.1 < d + 1 then 0 else c m
    have cc : c = ex u + c' := by
      funext m; show c m = ex u m + c' m; simp only [ex, c']
      split_ifs with h
      · rw [add_zero]; rfl
      · rw [zero_add]
    have M2 : M z *ᵥ c' = W z *ᵥ c' := by
      funext a; show ∑ m, M z a m * c' m = ∑ m, W z a m * c' m
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : m.1 < d + 1
      · simp only [c', ite_eq_left h, mul_zero]
      · show (dite _ _ _) * _ = _; rw [dite_eq_right h]
    have e1 : H z *ᵥ u + W z *ᵥ c' = 0 := by
      rw [← exs (M z) (H z) (fun a m => dite_eq_left m.2) u, ← M2, ← mulVec_add, ← cc]; exact hc0
    have e2 : W z *ᵥ c' = 0 := by
      have := congrArg (Pj (H z) *ᵥ ·) e1
      simpa only [mulVec_add, mulVec_mulVec, pj_H (h0 z), idm, zero_mulVec, zero_add, mulVec_zero] using this
    have e3 : c' = 0 := by
      have q1 := down z (B *ᵥ c') n le_rfl (by rw [mulVec_mulVec]; exact e2)
      have q2 : Pj K *ᵥ (B *ᵥ c') = 0 := by
        have : Prw H w z 1 = Pj K := by
          show Pj (H (w 0 z, z.2)) * 1 = _
          rw [w2, hK, Matrix.mul_one]
        rw [← this]; exact q1
      obtain ⟨u', hu'⟩ := pj_ker q2
      rw [← exs B K hBK u'] at hu'
      have q3 : c' = ex u' := by
        have := sub_eq_zero.2 hu'
        rw [← mulVec_sub] at this
        by_contra ne
        exact hB (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, sub_ne_zero.2 ne, this⟩)
      funext m
      by_cases h : m.1 < d + 1
      · exact ite_eq_left h
      · rw [q3]; exact dite_eq_right h
    have e4 : u = 0 := by
      rw [e3, mulVec_zero, add_zero] at e1
      exact (Matrix.mulVec_injective_iff.2 (li z)) (by rw [e1, mulVec_zero])
    refine c0 ?_
    rw [cc, e3, e4, add_zero]; funext m; simp only [ex]; split_ifs <;> rfl
  · have k : ∀ k, Prw H w (0, y) k = Prw H w (0, yy) k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        show Pj (H (w k (0, y), y)) * _ = Pj (H (w k (0, yy), yy)) * _
        rw [w4, w4, hK, hK, ih]
    funext a m
    show (dite _ _ _) = dite _ _ _
    have k' : W (0, y) = W (0, yy) := by show _ * B = _ * B; rw [k]
    rw [hK, hK, k']
end pj
end

end PT4.Dx
