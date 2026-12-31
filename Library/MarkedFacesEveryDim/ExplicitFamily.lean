/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.SmallChanges
public import Library.MarkedFacesEveryDim.FanStatements
public import Library.MarkedFacesEveryDim.RealizedEnd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
From one continuous semialgebraic family of cones with the property (*) to an explicit family over a model.
(1) `star_rk`. Let f be a facet with the form m, M the span of its marked rays, U its unmarked rays. The map M x R^U -> ker m, (z, c) -> z + sum c_u x_u is one to one: z is a combination of marked rays of f, so z + sum c_u x_u = 0 is a dependency of rays of f, and by (*) all c_u are 0, then z = 0. ker m has the dimension D + 1.
(2) `ext_moveN`. Let u be a list that agrees with x at the marked rays. The vectors u_w, w in f, are in the span of M and the u_w, w in U, of dimension <= dim M + |U| <= D + 1. So `fam_near` gives a distance d in the class such that each such list with |u - x| <= d has the table of x. Over T -> S take u = x at the marked rays and u = p at the unmarked ones.
(3) `famA_of`. Go to a closed model S1 of S; the condition goes up. FanA gives a family over S1 in the class of the continuous semialgebraic functions. By the approximation `apxN` there are a model S2 of S1 and regular functions p on S2 at most d from the coordinates of the unmarked rays. (2) gives a family over S2 with regular rays, whose facet forms are explicit (sums of products of determinants). The marked rays are the lists g over S2 themselves.

Notes on the statements. `FanA D` is a hypothesis here; it is not proved in this file. The approximation is the theorem `PT4.Cx.apxN`.
The numbers such as (8.2) and the letters of the theorems are labels of this argument; they are not the numbers of the paper.

=== STATEMENTS
* `star_rk`: in a facet the rank of the marked rays plus the number of the unmarked rays is at most D + 1, by (*).
* `ExtF`: one family with the lists g_j as faces of any dimensions and with (*);
* `ext_moveN`: its unmarked vertices can be moved a little, over each map T -> S.
* `nfrMD_model`: the condition of Theorem A goes up to a model.
* `famA_of`: FanA D (the family of cones over a closed base) gives FamA D (what `real_expl` needs).
* `span_ex`: an element of a span of listed vectors is a combination with coefficients on the list
* `ExtF.of`: the family of cones over a closed base
* `ext_model`: **FROM A FAMILY OF THE CLASS OVER A CLOSED SET TO AN EXPLICIT FAMILY OVER A MODEL**
* `theoremA_fan`: Theorem A from the family of cones over a closed base and the half "only if"
-/

/-! # Marked faces every dim: explicit family

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dx

open PT4.Dm PT4.Jl PT4.Fp PT4.Jf PT4.Dg PT4.Dw

open PT4.Jc (FunCls IsModel Expl basic_dn CD CDT cd_pull expl_cd)

open PT4.Noc (FacA)

variable {D : ℕ}

/-- an element of a span of listed vectors is a combination with coefficients on the list -/
theorem span_ex {E W : Type} [AddCommGroup E] [Module ℝ E] [Fintype W] {x : W → E} {s : Set W} {z : E} (h : z ∈ Submodule.span ℝ (x '' s)) : ∃ b : W → ℝ, (∀ w, b w ≠ 0 → w ∈ s) ∧ z = ∑ w, b w • x w := by
  classical
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨Pi.single w 1, fun w' h => ?_, ?_⟩
    · by_contra q; exact h (Pi.single_eq_of_ne (fun e => q (by rw [e]; exact hw)) _)
    · rw [Finset.sum_eq_single w (fun w' _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) fun h => (h (Finset.mem_univ _)).elim, Pi.single_eq_same, one_smul]
  | zero => exact ⟨fun _ => 0, fun w h => (h rfl).elim, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, p1, rfl⟩ := ha; obtain ⟨q, q1, rfl⟩ := hb
    refine ⟨fun w => p w + q w, fun w h => ?_, by simp only [add_smul, Finset.sum_add_distrib]⟩
    by_cases r : p w = 0
    · exact q1 w fun r' => h (by show p w + q w = 0; rw [r, r', add_zero])
    · exact p1 w r
  | smul c a _ ha =>
    obtain ⟨p, p1, rfl⟩ := ha
    exact ⟨fun w => c * p w, fun w h => p1 w fun r => h (by show c * p w = 0; rw [r, mul_zero]), by simp only [mul_smul, Finset.smul_sum]⟩

theorem ker_le {l z : EV (D + 2)} (h : l ⬝ᵥ z ≠ 0) : finrank ℝ (LinearMap.ker (vd l)) ≤ D + 1 := by
  have a : LinearMap.ker (vd l) < ⊤ := lt_top_iff_ne_top.2 fun k => h (by
    have : z ∈ LinearMap.ker (vd l) := by rw [k]; trivial
    exact this)
  have := Submodule.finrank_lt_finrank_of_lt a
  rw [finrank_top, finrank_fin_fun] at this; omega

/-- the rank of the marked rays and the number of the unmarked rays of a facet -/
theorem star_rk {W : Type} [Fintype W] {x : W → EV (D + 2)} {l z : EV (D + 2)} (lz : l ⬝ᵥ z ≠ 0) (A mk : W → Prop) (h0 : ∀ w, A w → l ⬝ᵥ x w = 0) (ind : ∀ b : W → ℝ, (∀ w, b w ≠ 0 → A w) → ∑ w, b w • x w = 0 → ∀ w, ¬ mk w → b w = 0) [Fintype {w // A w ∧ ¬ mk w}] :
    finrank ℝ (Submodule.span ℝ (x '' {w | A w ∧ mk w})) + Fintype.card {w // A w ∧ ¬ mk w} ≤ D + 1 := by
  classical
  let M := Submodule.span ℝ (x '' {w | A w ∧ mk w})
  let ψ : (M × ({w // A w ∧ ¬ mk w} → ℝ)) →ₗ[ℝ] EV (D + 2) := M.subtype.coprod (Fintype.linearCombination ℝ fun u : {w // A w ∧ ¬ mk w} => x u.1)
  have ψv : ∀ p, ψ p = p.1.1 + ∑ u, p.2 u • x u.1 := fun p => by simp [ψ, Fintype.linearCombination_apply]
  have rg : ∀ p, ψ p ∈ LinearMap.ker (vd l) := fun p => by
    rw [ψv]
    refine Submodule.add_mem _ (?_ : p.1.1 ∈ _) (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (h0 _ u.2.1))
    exact (Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact h0 w hw.1) : M ≤ LinearMap.ker (vd l)) p.1.2
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨m, c⟩ h
    rw [ψv] at h
    obtain ⟨b, b1, b2⟩ := span_ex m.2
    let b' : W → ℝ := fun w => b w + if hw : A w ∧ ¬ mk w then c ⟨w, hw⟩ else 0
    have s1 : ∑ w, (if hw : A w ∧ ¬ mk w then c ⟨w, hw⟩ else 0) • x w = ∑ u : {w // A w ∧ ¬ mk w}, c u • x u.1 := by
      rw [← Finset.sum_filter_of_ne (p := fun w => A w ∧ ¬ mk w) fun w _ h => by by_contra q; exact h (by rw [dite_eq_right q, zero_smul]), Finset.sum_subtype (Finset.univ.filter fun w => A w ∧ ¬ mk w) (p := fun w => A w ∧ ¬ mk w) fun w => by simp]
      exact Finset.sum_congr rfl fun u _ => by rw [dite_eq_left u.2]
    have z' := ind b' (fun w hw => by
      by_cases q : b w = 0
      · by_contra r
        exact hw (by simp only [b', q, zero_add]; exact dite_eq_right fun k => r k.1)
      · exact (b1 w q).1) (by simp only [b', add_smul, Finset.sum_add_distrib]; rw [s1, ← b2]; exact h)
    have c0 : c = 0 := funext fun u => by
      have := z' u.1 u.2.2
      have bu : b u.1 = 0 := by by_contra q; exact u.2.2 (b1 _ q).2
      simp only [b', bu, zero_add, dite_eq_left u.2] at this; exact this
    subst c0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
    exact Prod.ext (Subtype.ext h) rfl
  have := LinearMap.finrank_le_finrank_of_injective (f := ψ.codRestrict (LinearMap.ker (vd l)) rg) fun a b h => inj (congrArg Subtype.val h)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at this
  exact this.trans (ker_le lz)

/-- one family of cones in the class F in which the lists g_j are the vertex lists of faces of any dimensions, with the property (*) -/
def ExtF {S : Type} (F : Set (S → ℝ)) {J : Type} {V : J → Type} (g : S → ∀ j, V j → EV (D + 2)) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV (D + 2)) (m : S → Φ → EV (D + 2)) (Z : Φ → W → Prop) (e : ∀ j, V j → W), MFam F g x m Z e ∧ StarT x Z e

/-- the family of cones over a closed base -/
theorem ExtF.of {S : Type} {F : Set (S → ℝ)} {J : Type} {V : J → Type} {l : J → S → EV (D + 2)} {g : S → ∀ j, V j → EV (D + 2)} (X : ExtN F l g) : ExtF F g := by
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, St⟩ := X
  exact ⟨W, Φ, inferInstance, inferInstance, x, m, Z, e, MFam.of_facets P q1 q4 f q3 fun f => (St f).1, St⟩

/-- **THE UNMARKED VERTICES CAN BE MOVED**, by (*): over each T -> S, functions p_i of a class G near the coordinates of the unmarked vertices give a family of the same lists in G -/
theorem ext_moveN {S : Type} [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) {J : Type} {V : J → Type} {g : S → ∀ j, V j → EV (D + 2)} (X : ExtF F g) :
    ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (h : W × Fin (D + 2) → S → ℝ) (δ : S → ℝ), (∀ i, h i ∈ F) ∧ δ ∈ F ∧ (∀ y, 0 < δ y) ∧
      ∀ (T : Type) (θ : T → S) (G : Set (T → ℝ)), FunCls G → (∀ j v, CV G fun t => g (θ t) j v) → ∀ p : W × Fin (D + 2) → T → ℝ, (∀ i, p i ∈ G) → (∀ i t, |p i t - h i (θ t)| ≤ δ (θ t)) →
        ∃ (x' : T → W → EV (D + 2)) (l' : T → Φ → EV (D + 2)), MFam G (fun t => g (θ t)) x' l' Z e := by
  classical
  obtain ⟨W, Φ, _, _, x, m, Z, e, Q, St⟩ := X
  have P := Q.fam
  have q1 := Q.ex
  let mk : W → Prop := fun w => ∃ j v, w = e j v
  have low : ∀ y (u : W → EV (D + 2)), (∀ w, mk w → u w = x y w) → ∀ f, ∃ B : Submodule ℝ (EV (D + 2)), (∀ w, Z f w → u w ∈ B) ∧ finrank ℝ B ≤ D + 1 := fun y u hu f => by
    obtain ⟨i, hi⟩ := (P.pol y).nz f
    have k := star_rk (x := x y) hi.ne' (Z f) mk (fun w hw => (P.tab y f w).2 hw) fun b b1 b2 w hw => (St f).2 y b b1 b2 w fun j v h => hw ⟨j, v, h⟩
    refine ⟨Submodule.span ℝ (x y '' {w | Z f w ∧ mk w}) ⊔ Submodule.span ℝ (Set.range fun w : {w // Z f w ∧ ¬ mk w} => u w.1), fun w hw => ?_, ?_⟩
    · by_cases q : mk w
      · rw [hu w q]; exact Submodule.mem_sup_left (Submodule.subset_span ⟨w, ⟨hw, q⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨w, hw, q⟩, rfl⟩)
    · have a1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ (x y '' {w | Z f w ∧ mk w})) (Submodule.span ℝ (Set.range fun w : {w // Z f w ∧ ¬ mk w} => u w.1))
      have a2 := finrank_range_le_card (R := ℝ) fun w : {w // Z f w ∧ ¬ mk w} => u w.1
      have a3 : (Set.range fun w : {w // Z f w ∧ ¬ mk w} => u w.1).finrank ℝ = finrank ℝ (Submodule.span ℝ (Set.range fun w : {w // Z f w ∧ ¬ mk w} => u w.1)) := rfl
      omega
  obtain ⟨d, δ, δF, δ0, hδ⟩ := fam_near hF P.pol P.tab P.xr mk low
  refine ⟨W, Φ, inferInstance, inferInstance, Z, e, fun i y => x y i.1 i.2, δ, fun i => P.xr i.1 i.2, δF, δ0, fun T θ G hE gr p pe hp => ?_⟩
  let x' : T → W → EV (D + 2) := fun t w => if mk w then x (θ t) w else fun a => p (w, a) t
  have K := fun t => hδ (θ t) (x' t) (fun w hw => ite_eq_left hw) fun w a => by
    by_cases h : mk w
    · simp only [x', ite_eq_left h, sub_self, abs_zero]; exact (δ0 _).le
    · simp only [x', ite_eq_right h]; exact hp (w, a) t
  have old' : ∀ t j v, x' t (e j v) = g (θ t) j v := fun t j v => by
    have h : mk (e j v) := ⟨j, v, rfl⟩
    simp only [x', ite_eq_left h]; exact q1 (θ t) j v
  have xr' : ∀ w, CV G fun t => x' t w := fun w => by
    by_cases h : mk w
    · obtain ⟨j, v, rfl⟩ := h
      simp only [old']; exact gr j v
    · simp only [x', ite_eq_right h]; exact fun a => pe (w, a)
  exact ⟨x', fun t f => nF (x' t) {w | Z f w} (d f), ⟨fun t => (K t).1, fun t => (K t).2, xr', fun f => nF_cls hE xr' _ _⟩, old', Q.inj, Q.fac, Q.one⟩

section

variable {s s' : Type} [Fintype s] [Fintype s'] {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)}

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- the condition of Theorem A goes up to a model -/
theorem nfrMD_model {j0 : J} {θ : Basic E' H' ≃ₜ Basic E H} (hθ : IsModel E H E' H' θ) {g : Basic E H → ∀ j, V j → EV (D + 2)} (N : NFrMD j0 (CsF (Basic E H)) (CsG (Basic E H)) L g) : NFrMD j0 (CsF (Basic E' H')) (CsG (Basic E' H')) L fun y => g (θ y) := by
  rw [csF_eq (basic_dn _ _), csG_eq (basic_dn _ _)] at N ⊢
  obtain ⟨l, v, h1, h2, h3, A, h4, K, Ho, k1, k2, k3, k4, k5, k6⟩ := N
  exact ⟨fun j y => l j (θ y), v, fun j i => cd_pull θ.continuous hθ (h1 j i), fun y => h2 _, h3, fun j y => A j (θ y), fun y => h4 _,
    K, fun j z => Ho j (z.1, θ z.2), fun j a b => cdt_pull θ.continuous hθ (k1 j a b), fun j z => k2 _ _, fun z => k3 _, fun z => k4 _, fun j y => k5 _ _, fun j y => k6 _ _⟩

/-- **FROM A FAMILY OF THE CLASS OVER A CLOSED SET TO AN EXPLICIT FAMILY OVER A MODEL** -/
theorem ext_model {s1 : Type} [Fintype s1] {E1 H1 : Finset (MvPolynomial s1 ℚ)} (cl : IsClosed (Basic E1 H1)) [Nonempty (Basic E1 H1)] {g : Basic E1 H1 → ∀ j, V j → EV (D + 2)} (gr : ∀ j v a, Reg E1 H1 fun y => g y j v a) (Y : ExtF (CD (Basic E1 H1)) g) :
    ∃ (s2 : Type) (_ : Fintype s2) (E2 H2 : Finset (MvPolynomial s2 ℚ)) (θ : Basic E2 H2 ≃ₜ Basic E1 H1) (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : Basic E2 H2 → W → EV (D + 2)) (l : Basic E2 H2 → Φ → EV (D + 2)) (Z : Φ → W → Prop) (e : ∀ j, V j → W),
      IsModel E1 H1 E2 H2 θ ∧ MFam {f | Expl E2 H2 f} (fun y => g (θ y)) x l Z e := by
  obtain ⟨W, Φ, _, _, Z, e, h, δ, d1, d2, d3, d4⟩ := ext_moveN (cd_cls _) Y
  obtain ⟨s2, _, E2, H2, θ2, h2, p, p1, p2⟩ := PT4.Cx.apxN s1 E1 H1 cl (W × Fin (D + 2)) h δ d1 d2 d3
  obtain ⟨x', l', M⟩ := d4 _ θ2 {f | Expl E2 H2 f} (PT4.Jl.expl_cls E2 H2) (fun j v a => .reg (PT4.Jm.pullM h2 (gr j v a))) p (fun i => .reg (p1 i)) p2
  exact ⟨s2, inferInstance, E2, H2, θ2, W, Φ, inferInstance, inferInstance, x', l', Z, e, h2, M⟩

end

/-- the families of cones over closed sets give explicit families over models, for every non-empty basic set -/
theorem famA_of (X : FanA D) : FamA D := by
  intro s _ E H ne J _ j0 V _ L g J2 gr hL N
  obtain ⟨s1, _, E1, H1, θ1, cl, h1, -⟩ := PT4.Jm.modelEx s E H 0 (fun _ _ => 0) fun i => i.elim0
  have ne1 : (Basic E1 H1).Nonempty := ⟨_, (θ1.symm ⟨_, ne.some_mem⟩).2⟩
  have : Nonempty (Basic E1 H1) := ne1.to_subtype
  have gr1 : ∀ j v a, Reg E1 H1 fun y => g (θ1 y) j v a := fun j v a => PT4.Jm.pullM h1 (gr j v a)
  obtain ⟨l, -, -, Y⟩ := X s1 E1 H1 ne1 cl J j0 V L (fun y => g (θ1 y)) J2 (fun j v a => expl_cd (.reg (gr1 j v a))) (fun y => hL _) (nfrMD_model h1 N)
  obtain ⟨s2, _, E2, H2, θ2, W, Φ, _, _, x', l', Z, e, h2, M⟩ := ext_model cl gr1 (ExtF.of Y)
  exact ⟨s2, inferInstance, E2, H2, θ2.trans θ1, W, Φ, inferInstance, inferInstance, x', l', Z, e, PT4.Jm.isM_trans h1 h2, M⟩

/-- Theorem A from the family of cones over a closed base and the half "only if" -/
theorem theoremA_fan (hD : 3 ≤ D) (X : FanA D) (o : OnlyIfA D) : TheoremA D := theoremA_of hD (famA_of X) o

end PT4.Dx
