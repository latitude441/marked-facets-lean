/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowThinB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_thin_gen. As in the paper. By `st_pattern` it is enough that for each vertex form ψ of x(λ',G') with the zero set T the vectors of x(λ,G') with names in T are killed by a form that is not 0. (i) By (W4) and the distance 3/n_* the sides and steep caps in T depend on the height of one pin only (`one_pin`). (ii) A partner in the thin set: for λ near λ' take the member a of the family with the same vectors m^i (`sec`). The w_ν are the same. If the pin of (i) belongs to g_k, change G_k a little so that its height is the same. So all vectors in T but the g_i are the same in x(λ,G') and in the list of the partner, which has the same independent subsets as x(λ',G'). (iii) By st:onecut T contains at most one g_i. If the rest T' has rank at most d-1, T has rank at most d. If T' has rank d, move G_i: then ψ kills all D with D(r_i) = 0 (and D(π) = 0), so ψ = α ev_(r_i) + β ev_π with α, β >= 0, and one of them is 0. The zeros of ev_(r_i) and of ev_π are constant. This part is the abstract theorem `PT4.Dm.W.thin`; here its hypotheses are proved for the list of the paper, with the form P_i = (K_0+s_i) ev_(r_i) in the place of p_i and the form ev_(q_0) in the place of h^0.

st_thin. `st_thin_gen` with A = the lists p of forms on E. A continuous choice of p'' with given vectors m^i is p''_i = a_i (c + m^i.f + s_i t), where a_i and s_i belong to p'_i. It is p' for the vectors of p', and the vectors m^i of λ~(p'') are the given ones, because a multiple of h^0 changes s_i° only.

Definitions. `LD.pin`: The evaluation at the pin j with the height Z j. `WinAt`: The rim columns are good; the coefficient of Z is > 0 in each element of b; all sides, all s_j, 1 - s_j and all steep caps are > 0 at q_0 and at all r_i; at a pin the sides of B_1, the s_j, 1 - s_j, the steep caps of the other pins and all other elements of b are > 0; if a steep cap of a pin is <= 0 at a point with X >= x^2, Z >= z^2, s in [0,1]^r, then |x - x_0| < 1/n_*; g_i > 0 at q_0 and at r_i' for i' ≠ i. `cf`: a form on the coordinates (c,f,t) as a form on E. `hz`: The form h^0 of the star: h^0 ∘ B = -t. `par`: The parameter (m,s) of a form q with q∘B = a (c + m.f + s t). `lamt`: λ~(p) = the parameter of the star (h^0; p + c(p) h^0). `qf`: The form with the coordinates a (c + m.f + s t).

=== STATEMENTS
* sign_near : The signs of the pins near a point where the facts of the window hold
* rk_ker : If a form that is not 0 kills the vectors, they have rank at most d
* xL_span : The list spans F_r
* xL_pos : The evaluation at (0,1+ε,0,1+ε; 1/2, .., 1/2) is positive on the list
* st_thin_gen : FROM THE THIN SET TO ALL STARS, for a family `lamt` of parameters over any space A. Let a' be a point with the parameter λ' = lamt a', and G' in F^0. Suppose that the set of the independent subsets of x(lamt a, G), as sets of names, is constant for (a,G) near (a',G'). Then the pattern of x(λ,G') is constant for ALL λ near λ'. Note: The list is `xL`. "Near the start values" enters by what the proof uses: the facts (W1), (W2), (W4) at (λ',G') (`WinAt`), the statement of st:onecut there (`one`), and the polytope facts `StarPoly` near the vectors m^i of λ'. In the paper lamt is p ↦ λ~(p); the only property that is used is that the m^i of λ~(p) can be moved freely (`sec`: a continuous choice of p with given m^i). The version with the forms p on E is `st_thin`.
* st_thin : Let (p',G') be near the start values, and suppose that the set of the independent subsets of x(λ~(p),G), as sets of names, is constant for (p,G) near (p',G'). Then the pattern of x(λ,G') is constant for all λ near λ' = λ~(p'). Note: E is a real space of finite dimension with the linear coordinates B = (c,f,t) of the paper, h^0 = -t; p' has positive coefficients at c; the function c(p) is continuous at p'. "Near the start values" enters by the facts of the window that hold there: (W1), (W2), (W4) and the signs of the g_i (`WinAt`), st:onecut (`one`; proved near the start values in `onecut_all`), the polytope facts for Φ near λ' (`StarPoly`), F continuous (the vertices are regular functions of the m^i), and the fixed choices for the pins (`Fix`; each element of B has a pin). Constant pattern: x(λ,G') and x(λ',G') have the same pattern (`SamePat`) for all λ in a neighbourhood of λ'.
-/

/-! # Marked facet steps: window thin c

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

open PT4.Dm (EV Extr)

open PT4.Dm.W (gA cA hA lA thA Abs PT thin dot_at)

section win

variable {r : ℕ} {I V J : Type}

/-- the evaluation at the pin j with the height Z j -/
noncomputable def LD.pin {B : Type} (D : LD r B J) (Z : J → ℝ) (j : J) : FF r →ₗ[ℝ] ℝ := ev (D.x0 j) (D.x0 j ^ 2) (D.z0 j) (Z j) (D.s0 j)

/--
the rim columns are good; the coefficient of Z is > 0 in each element of b; all sides, all s_j, 1 - s_j and all steep caps are > 0 at q_0 and at all r_i; at a pin the sides of B_1, the s_j, 1 - s_j, the steep caps of the other pins and all other elements of b are > 0; if a steep cap of a pin is <= 0 at a point with X >= x^2, Z >= z^2, s in [0,1]^r, then |x - x_0| < 1/n_*; g_i > 0 at q_0 and at r_i' for i' ≠ i -/
structure WinAt (D : LD r (V ⊕ I) J) (la : I → FV r × ℝ) (b : V ⊕ I → FF r) : Prop where
  rim : D.Rim (D.ht b)
  z4 : ∀ a, 0 < (b a).1 4
  w1q : ∀ k, 0 < evq (D.core (D.ht b) k)
  w1r : ∀ i k, 0 < evr D.ka D.δ D.K0 (la i) (D.core (D.ht b) k)
  w1p : ∀ j, (∀ a, 0 < D.pin (D.ht b) j (sB (sdc D.row a))) ∧ ∀ l, 0 < D.s0 j l ∧ D.s0 j l < 1
  w2y : ∀ j j' i, j' ≠ j → 0 < D.pin (D.ht b) j (D.core (D.ht b) (.inr (.inr (.inr (j', i)))))
  w2b : ∀ j a, a ≠ D.q j → 0 < D.pin (D.ht b) j (b a)
  w4 : ∀ j i (x X z Z : ℝ) (s : Fin r → ℝ), x ^ 2 ≤ X → z ^ 2 ≤ Z → (∀ l, 0 ≤ s l ∧ s l ≤ 1) → ev x X z Z s (D.core (D.ht b) (.inr (.inr (.inr (j, i))))) ≤ 0 → |x - D.x0 j| < 1 / D.n
  gq : ∀ i, 0 < evq (b (.inr i))
  gr : ∀ i i', i' ≠ i → 0 < evr D.ka D.δ D.K0 (la i) (b (.inr i'))

theorem pin_own {B : Type} (D : LD r B J) (Z : J → ℝ) (j : J) (i) : D.pin Z j (D.core Z (.inr (.inr (.inr (j, i))))) = 0 := by
  show ev _ _ _ _ _ (Yc D.K (D.x0 j) (D.z0 j) (Z j) (D.s0 j) (D.par j i (Z j))) = 0
  rw [ev_Yc]; simp [Dl]; right; ring

theorem pin_ht {B : Type} (D : LD r B J) (b : B → FF r) (j : J) (h : (b (D.q j)).1 4 ≠ 0) : D.pin (D.ht b) j (b (D.q j)) = 0 := by
  unfold LD.pin; rw [ev_LL h]; simp [LD.ht]

theorem pin_cont {B X : Type} [TopologicalSpace X] (D : LD r B J) (j : J) {Z : X → J → ℝ} {w : X → FF r} {x : X} (hZ : ContinuousAt Z x) (hw : ContinuousAt w x) : ContinuousAt (fun x => D.pin (Z x) j (w x)) x := by
  have c : Continuous fun y : (J → ℝ) × FF r => D.pin y.1 j y.2 := by unfold LD.pin; simp only [ev_app]; fun_prop
  exact c.continuousAt.comp (f := fun x => (Z x, w x)) (hZ.prodMk hw)

variable [Finite J] [Finite I] [Finite V]

/-- the signs of the pins near a point where the facts of the window hold -/
theorem sign_near (D : LD r (V ⊕ I) J) (hf : D.Fix) {la : I → FV r × ℝ} {b1 : V ⊕ I → FF r} (W : WinAt D la b1) : ∀ᶠ b in 𝓝 b1, (∀ a, 0 < (b a).1 4) ∧
    (∀ j k, 0 ≤ D.pin (D.ht b) j (D.core (D.ht b) k) ∧ (D.pin (D.ht b) j (D.core (D.ht b) k) = 0 ↔ D.pin (D.ht b1) j (D.core (D.ht b1) k) = 0)) ∧
    ∀ j a, 0 ≤ D.pin (D.ht b) j (b a) ∧ (D.pin (D.ht b) j (b a) = 0 ↔ a = D.q j) := by
  have cH : ContinuousAt D.ht b1 := ht_cont D fun j => (W.z4 _).ne'
  have ca : ∀ a, ContinuousAt (fun b : V ⊕ I → FF r => b a) b1 := fun a => (continuous_apply a).continuousAt
  have cc : ∀ k, ContinuousAt (fun b : V ⊕ I → FF r => D.core (D.ht b) k) b1 := fun k => ContinuousAt.comp (g := fun Z => D.core Z k) (core_cont hf W.rim k) cH
  have e1 : ∀ᶠ b in 𝓝 b1, ∀ a, 0 < (b a).1 4 := eventually_all.2 fun a => by
    have : ContinuousAt (fun b : V ⊕ I → FF r => (b a).1 4) b1 := ((continuous_apply (4 : Fin 5)).comp (continuous_fst.comp (continuous_apply a))).continuousAt
    exact this.eventually (lt_mem_nhds (W.z4 a))
  have e2 : ∀ᶠ b in 𝓝 b1, ∀ j a, a ≠ D.q j → 0 < D.pin (D.ht b) j (b a) := eventually_all.2 fun j => eventually_all.2 fun a => by
    by_cases q : a = D.q j
    · exact Eventually.of_forall fun _ h => absurd q h
    · exact ((pin_cont D j cH (ca a)).eventually (lt_mem_nhds (W.w2b j a q))).mono fun _ h _ => h
  have e3 : ∀ᶠ b in 𝓝 b1, ∀ j j' i, j' ≠ j → 0 < D.pin (D.ht b) j (D.core (D.ht b) (.inr (.inr (.inr (j', i))))) := eventually_all.2 fun j => eventually_all.2 fun j' => eventually_all.2 fun i => by
    by_cases q : j' = j
    · exact Eventually.of_forall fun _ h => absurd q h
    · exact ((pin_cont D j cH (cc _)).eventually (lt_mem_nhds (W.w2y j j' i q))).mono fun _ h _ => h
  have e4 : ∀ᶠ b in 𝓝 b1, ∀ j a, 0 < D.pin (D.ht b) j (sB (sdc D.row a)) := eventually_all.2 fun j => eventually_all.2 fun a =>
    (pin_cont D j cH continuousAt_const).eventually (lt_mem_nhds ((W.w1p j).1 a))
  filter_upwards [e1, e2, e3, e4, cH.eventually (Rim_near hf W.rim), cH.eventually (order_near hf W.rim)] with b h1 h2 h3 h4 h5 h6
  have pos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 ≤ x ∧ (x = 0 ↔ y = 0) := fun hx hy => ⟨hx.le, ⟨fun e => absurd e hx.ne', fun e => absurd e hy.ne'⟩⟩
  refine ⟨h1, fun j k => ?_, fun j a => ?_⟩
  · rcases k with a | a | ⟨l, _ | _⟩ | ⟨j', i⟩
    · show 0 ≤ D.pin _ j (sA _) ∧ (D.pin _ j (sA _) = 0 ↔ D.pin _ j (sA _) = 0)
      unfold LD.pin; rw [ev_sA, ev_sA]
      exact ⟨side_pin hf h5 j a, side_pin_iff hf W.rim h5 h6 j a⟩
    · exact pos (h4 j a) ((W.w1p j).1 a)
    · have : ∀ Z, D.pin Z j (sJ l) = D.s0 j l := fun Z => ev_sJ _ _ _ _ _ _
      exact pos ((this _).symm ▸ ((W.w1p j).2 l).1) ((this _).symm ▸ ((W.w1p j).2 l).1)
    · have : ∀ Z, D.pin Z j (one1 - sJ l) = 1 - D.s0 j l := fun Z => by unfold LD.pin; rw [map_sub, ev_one, ev_sJ]
      have k : 0 < 1 - D.s0 j l := by linarith [((W.w1p j).2 l).2]
      exact pos ((this _).symm ▸ k) ((this _).symm ▸ k)
    · by_cases q : j' = j
      · subst q; rw [pin_own, pin_own]; exact ⟨le_rfl, Iff.rfl⟩
      · exact pos (h3 j j' i q) (W.w2y j j' i q)
  · by_cases q : a = D.q j
    · subst q; rw [pin_ht D b j (h1 _).ne']; exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · have := h2 j a q; exact ⟨this.le, ⟨fun e => absurd e this.ne', fun e => absurd e q⟩⟩

end win

section thin

variable {r : ℕ} {I V J : Type} [Fintype V]

/-- if a form that is not 0 kills the vectors, they have rank at most d -/
theorem rk_ker {ψ : FF r →ₗ[ℝ] ℝ} (h : ψ ≠ 0) {S : Set (FF r)} (hS : ∀ w ∈ S, ψ w = 0) : finrank ℝ (Submodule.span ℝ S) + 1 ≤ finrank ℝ (FF r) := by
  have le : Submodule.span ℝ S ≤ LinearMap.ker ψ := Submodule.span_le.2 fun w hw => hS w hw
  have a := Submodule.finrank_mono le
  have b := LinearMap.finrank_range_add_finrank_ker ψ
  have c : 0 < finrank ℝ (LinearMap.range ψ) := by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]; exact fun e => h (LinearMap.range_eq_bot.1 e)
  omega

/-- the list spans F_r -/
theorem xL_span [Finite J] (D : LD r (V ⊕ I) J) (hf : D.Fix) (F : (I → FV r) → V → FV r) (la : I → FV r × ℝ) (G : I → FF r) : Submodule.span ℝ (Set.range (xL D F la G)) = ⊤ := by
  by_contra q
  obtain ⟨ψ, h0, h⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
  have z : ∀ k, ψ (D.core (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G)) k) = 0 := fun k => h (Submodule.subset_span ⟨.inl k, rfl⟩)
  obtain ⟨l, _, _, _, _, _, l0, e, -⟩ := st_points D hf.hn hf.hH _ h0 fun k => (z k).ge
  obtain ⟨l', _, _, _, _, _, l0', e', -⟩ := st_points D hf.hn hf.hH (D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G)) (ψ := -ψ) (neg_ne_zero.2 h0) fun k => by rw [LinearMap.neg_apply, z, neg_zero]
  have a : ψ one1 = l := by rw [e, LinearMap.smul_apply, ev_one]; simp
  have b : -ψ one1 = l' := by rw [← LinearMap.neg_apply, e', LinearMap.smul_apply, ev_one]; simp
  linarith

/-- the evaluation at (0,1+ε,0,1+ε; 1/2, .., 1/2) is positive on the list -/
theorem xL_pos [Finite I] [Finite J] (D : LD r (V ⊕ I) J) {F : (I → FV r) → V → FV r} {la : I → FV r × ℝ} {G : I → FF r} (W : WinAt D la (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G)) :
    ∃ ψ : Dual ℝ (FF r), ∀ u, 0 < ψ (xL D F la G u) := by
  let φ : ℝ → FF r →ₗ[ℝ] ℝ := fun t => ev 0 (1 + t) 0 (1 + t) fun _ => 1 / 2
  have e : ∀ t w, φ t w = evq w + t * (w.1 2 + w.1 4) := fun t w => by show ev _ _ _ _ _ w = ev _ _ _ _ _ w + _; rw [ev_app, ev_app]; ring
  have pos : ∀ w : FF r, 0 < evq w → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t w := fun w hw => nhdsWithin_le_nhds (by
    have c : Continuous fun t => φ t w := by simp only [e]; fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (by show 0 < φ 0 w; rw [e]; simpa using hw)))
  have all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u, 0 < φ t (xL D F la G u) := eventually_all.2 fun u => by
    rcases u with k | ν | i
    · exact pos _ (W.w1q k)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      show 0 < φ t (Lam0 D.ka D.δ 1 _)
      rw [e, evq_Lam0]
      simp only [Lam0, w0, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp; ring_nf; simpa using ht
    · exact pos _ (W.gq i)
  obtain ⟨t, ht⟩ := all.exists
  exact ⟨φ t, ht⟩

/-- FROM THE THIN SET TO ALL STARS, for a family `lamt` of parameters over any space A. Let a' be a point with the parameter λ' = lamt a', and G' in F^0. Suppose that the set of the independent subsets of x(lamt a, G), as sets of names, is constant for (a,G) near (a',G'). Then the pattern of x(λ,G') is constant for ALL λ near λ'.
HAND PROOF. As in the paper. By `st_pattern` it is enough that for each vertex form ψ of x(λ',G') with the zero set T the vectors of x(λ,G') with names in T are killed by a form that is not 0.
(i) By (W4) and the distance 3/n_* the sides and steep caps in T depend on the height of one pin only (`one_pin`).
(ii) A partner in the thin set: for λ near λ' take the member a of the family with the same vectors m^i (`sec`). The w_ν are the same. If the pin of (i) belongs to g_k, change G_k a little so that its height is the same. So all vectors in T but the g_i are the same in x(λ,G') and in the list of the partner, which has the same independent subsets as x(λ',G').
(iii) By st:onecut T contains at most one g_i. If the rest T' has rank at most d-1, T has rank at most d. If T' has rank d, move G_i: then ψ kills all D with D(r_i) = 0 (and D(π) = 0), so ψ = α ev_(r_i) + β ev_π with α, β >= 0, and one of them is 0. The zeros of ev_(r_i) and of ev_π are constant.
This part is the abstract theorem `PT4.Dm.W.thin`; here its hypotheses are proved for the list of the paper, with the form P_i = (K_0+s_i) ev_(r_i) in the place of p_i and the form ev_(q_0) in the place of h^0.
FIDELITY. The list is `xL`. "Near the start values" enters by what the proof uses: the facts (W1), (W2), (W4) at (λ',G') (`WinAt`), the statement of st:onecut there (`one`), and the polytope facts `StarPoly` near the vectors m^i of λ'. In the paper lamt is p ↦ λ~(p); the only property that is used is that the m^i of λ~(p) can be moved freely (`sec`: a continuous choice of p with given m^i). The version with the forms p on E is `st_thin`. -/
theorem st_thin_gen [Finite I] [Finite J] (D : LD r (V ⊕ I) J) (hf : D.Fix) (hk : D.ka ≠ 0) (hd : D.δ ≠ 0) (sur : Function.Surjective D.q) {inc : V → I → Prop} {F : (I → FV r) → V → FV r}
    {A : Type} [TopologicalSpace A] {lamt : A → I → FV r × ℝ} {a' : A} {G' : I → FF r}
    (hF : ∀ᶠ m in 𝓝 (fun i => (lamt a' i).1), StarPoly m (F m) inc) (hFc : ContinuousAt F fun i => (lamt a' i).1) (hs : ∀ i, 0 < D.K0 + (lamt a' i).2) (hl : ContinuousAt lamt a')
    (sec : ∃ pp : (I → FV r) → A, ContinuousAt pp (fun i => (lamt a' i).1) ∧ pp (fun i => (lamt a' i).1) = a' ∧ ∀ᶠ m in 𝓝 (fun i => (lamt a' i).1), ∀ i, (lamt (pp m) i).1 = m i)
    (hG : ∀ i, evq (G' i) = 0) (W : WinAt D (lamt a') (BB D.ka D.δ D.K0 (F fun i => (lamt a' i).1) (lamt a') G'))
    (one : ∀ ψ : FF r →ₗ[ℝ] ℝ, ψ ≠ 0 → (∀ u, 0 ≤ ψ (xL D F (lamt a') G' u)) → ∀ i k, ψ (xL D F (lamt a') G' (.inr (.inr i))) = 0 → ψ (xL D F (lamt a') G' (.inr (.inr k))) = 0 → i = k)
    (mat : ∀ᶠ y : A × (I → FF r) in 𝓝 (a', G'), (∀ i, evq (y.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
      LinearIndependent ℝ (fun u : S => xL D F (lamt y.1) y.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt a') G' u)) :
    ∀ᶠ la in 𝓝 (lamt a'), SamePat (xL D F la G') (xL D F (lamt a') G') := by
  classical
  haveI := Fintype.ofFinite J
  obtain ⟨pp, pc, pa, pm⟩ := sec
  set la' := lamt a' with hla
  set b1 := BB D.ka D.δ D.K0 (F fun i => (la' i).1) la' G' with hb1
  set Z1 := D.ht b1 with hZ1
  have SP1 := hF.self_of_nhds
  have hs' : ∀ i, D.K0 + (la' i).2 ≠ 0 := fun i => (hs i).ne'
  -- V, J are not empty
  haveI : Nonempty V := by
    obtain ⟨a, -, h, -⟩ := SP1.gen 1 0 fun i => by simp [dt]
    by_contra q; rw [not_nonempty_iff] at q; simp at h
  haveI : Nonempty J := by obtain ⟨j, -⟩ := sur (.inl (Classical.arbitrary V)); exact ⟨j⟩
  -- the box of the heights
  obtain ⟨η, η0, box⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((Rim_near hf W.rim).and (order_near hf W.rim))
  have box : ∀ Z : J → ℝ, (∀ j, |Z j - Z1 j| ≤ η) → D.Rim Z ∧ ∀ a b, D.col Z a < D.col Z b ↔ D.col Z1 a < D.col Z1 b := fun Z h => box (by
    rw [Metric.mem_closedBall, dist_pi_le_iff η0.le]; exact h)
  let cl : (J → ℝ) → J → ℝ := fun Z j => max (Z1 j - η) (min (Z1 j + η) (Z j))
  have cl1 : ∀ Z j, |cl Z j - Z1 j| ≤ η := fun Z j => by
    rw [abs_le]
    constructor
    · have := le_max_left (Z1 j - η) (min (Z1 j + η) (Z j)); show _ ≤ max _ _ - _; linarith
    · have : max (Z1 j - η) (min (Z1 j + η) (Z j)) ≤ Z1 j + η := max_le (by linarith) (min_le_left _ _)
      show max _ _ - _ ≤ _; linarith
  have cl2 : ∀ Z : J → ℝ, (∀ j, |Z j - Z1 j| ≤ η) → cl Z = Z := fun Z h => by
    funext j; have := abs_le.1 (h j)
    show max _ (min _ _) = _
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have clc : Continuous cl := continuous_pi fun j => continuous_const.max (continuous_const.min (continuous_apply j))
  -- the words of the abstract theorem
  let core' : Kn D → (J → ℝ) → EV (r + 5) := fun k H => Vc r (D.core (cl H) k)
  let ht' : J → EV (r + 5) → ℝ := fun j v => LL ((Vc r).symm v) (D.x0 j) (D.z0 j) (D.s0 j)
  let pn' : J → ℝ → EV (r + 5) := fun j Z => du (ev (D.x0 j) (D.x0 j ^ 2) (D.z0 j) Z (D.s0 j))
  let o : EV (r + 5) := Vc r one1
  let h0 : EV (r + 5) := du evq
  let bz : EV (r + 5) := du (co1 4)
  let wf : (I → EV (r + 5)) → V → EV (r + 5) := fun P ν => Vc r (wv D.ka D.δ (F fun e => mP D.ka D.δ (P e)) ν)
  let c : (I → EV (r + 5)) → I → ℝ := fun P i => fo (P i) w0 * (D.K0 + (lamt (pp fun e => mP D.ka D.δ (P e)) i).2) - fo (P i) one1
  let P1 : I → EV (r + 5) := fun i => Pv D.ka D.δ D.K0 (la' i)
  let G1 : I → EV (r + 5) := fun i => Vc r (G' i)
  have bzd : ∀ g : FF r, bz ⬝ᵥ Vc r g = g.1 4 := fun g => du_dot _ _
  have w1 : ∀ i, fo (P1 i) w0 = 1 := fun i => Pv_w0 (hs' i)
  have o1 : ∀ i, fo (P1 i) one1 = D.K0 + (la' i).2 := fun i => Pv_one _
  have m1 : ∀ i, mP D.ka D.δ (P1 i) = (la' i).1 := fun i => congrArg Prod.fst (lP_Pv hk hd (hs' i))
  have mfun : (fun e => mP D.ka D.δ (P1 e)) = fun i => (la' i).1 := funext m1
  have lfun : (fun e => lP D.ka D.δ D.K0 (P1 e)) = la' := funext fun i => lP_Pv hk hd (hs' i)
  -- the list of the abstract theorem
  have hcA : ∀ P G : I → EV (r + 5), (∀ i, fo (P i) w0 ≠ 0 ∧ fo (P i) one1 ≠ 0) → cA o (wf P) P G = fun a => Vc r (BB D.ka D.δ D.K0 (F fun i => (lP D.ka D.δ D.K0 (P i)).1) (fun i => lP D.ka D.δ D.K0 (P i)) (fun i => (Vc r).symm (G i)) a) := by
    intro P G hP
    funext a
    rcases a with ν | i
    · rfl
    · show gA (Vc r one1) (P i) (G i) = Vc r (gi D.ka D.δ D.K0 (lP D.ka D.δ D.K0 (P i)) ((Vc r).symm (G i)))
      rw [← gA_lP hk hd D.K0 (hP i).1 (hP i).2, LinearEquiv.apply_symm_apply]
  have hhA : ∀ b : V ⊕ I → FF r, hA ht' D.q (fun a => Vc r (b a)) = D.ht b := fun b => by
    funext j; show LL ((Vc r).symm (Vc r (b (D.q j)))) _ _ _ = _; rw [LinearEquiv.symm_apply_apply]; rfl
  have hlA : ∀ b : V ⊕ I → FF r, (∀ j, |D.ht b j - Z1 j| ≤ η) → lA ht' D.q core' (fun a => Vc r (b a)) = fun v => Vc r (D.lst b v) := fun b hb => by
    funext v
    rcases v with k | a
    · show Vc r (D.core (cl (hA ht' D.q fun a => Vc r (b a))) k) = Vc r (D.core (D.ht b) k)
      rw [hhA, cl2 _ hb]
    · rfl
  have nz1 : ∀ i, fo (P1 i) w0 ≠ 0 ∧ fo (P1 i) one1 ≠ 0 := fun i => by rw [w1, o1]; exact ⟨one_ne_zero, hs' i⟩
  have g1e : cA o (wf P1) P1 G1 = fun a => Vc r (b1 a) := by
    rw [hcA P1 G1 nz1]
    have : (fun i => (Vc r).symm (G1 i)) = G' := funext fun i => LinearEquiv.symm_apply_apply _ _
    funext a
    rw [this, lfun, show (fun i => (lP D.ka D.δ D.K0 (P1 i)).1) = fun i => (la' i).1 from mfun]
  have box0 : ∀ j, |D.ht b1 j - Z1 j| ≤ η := fun j => by rw [hZ1, sub_self, abs_zero]; exact η0.le
  have x1e : lA ht' D.q core' (cA o (wf P1) P1 G1) = fun v => Vc r (xL D F la' G' v) := by rw [g1e, hlA _ box0]; rfl
  have cr1 : ∀ k, core' k (hA ht' D.q (cA o (wf P1) P1 G1)) = Vc r (D.core Z1 k) := fun k => congrFun x1e (.inl k)
  have P1v : ∀ i w, P1 i ⬝ᵥ Vc r w = (D.K0 + (la' i).2) * evr D.ka D.δ D.K0 (la' i) w := fun i w => by
    show du _ ⬝ᵥ _ = _; rw [du_dot]; rfl
  -- continuity
  have cm : ContinuousAt (fun (P : I → EV (r + 5)) e => mP D.ka D.δ (P e)) P1 := continuousAt_pi.2 fun e => ContinuousAt.comp (g := mP D.ka D.δ) (f := fun P : I → EV (r + 5) => P e) (mP_cont (nz1 e).1) (continuous_apply e).continuousAt
  have cm' : Tendsto (fun (P : I → EV (r + 5)) e => mP D.ka D.δ (P e)) (𝓝 P1) (𝓝 fun i => (la' i).1) := by rw [← mfun]; exact cm
  have cpp : ContinuousAt (fun P : I → EV (r + 5) => pp fun e => mP D.ka D.δ (P e)) P1 := ContinuousAt.comp (g := pp) (by rw [mfun]; exact pc) cm
  have ppa : pp (fun e => mP D.ka D.δ (P1 e)) = a' := by rw [mfun, pa]
  have cft : ∀ (i : I) (w : FF r), ContinuousAt (fun P : I → EV (r + 5) => fo (P i) w) P1 := fun i w => ((fo_cont w).comp (continuous_apply i)).continuousAt
  have hc : ContinuousAt c P1 := continuousAt_pi.2 fun i => by
    have a1 : ContinuousAt (fun P : I → EV (r + 5) => lamt (pp fun e => mP D.ka D.δ (P e))) P1 := ContinuousAt.comp (g := lamt) (by rw [ppa]; exact hl) cpp
    have a2 : ContinuousAt (fun P : I → EV (r + 5) => (lamt (pp fun e => mP D.ka D.δ (P e)) i).2) P1 := ((continuousAt_pi.1 a1) i).snd
    exact ((cft i w0).mul (continuousAt_const.add a2)).sub (cft i one1)
  have c0 : c P1 = 0 := by
    funext i; show fo (P1 i) w0 * (D.K0 + (lamt (pp fun e => mP D.ka D.δ (P1 e)) i).2) - fo (P1 i) one1 = 0
    rw [ppa, w1, o1, one_mul, sub_eq_zero]
  have hP1 : thA h0 c P1 = P1 := by funext i; show P1 i + c P1 i • h0 = P1 i; rw [c0]; simp
  have hw : ContinuousAt wf P1 := by
    have cw : ContinuousAt (fun x : (I → FV r × ℝ) × (I → FF r) => fun ν => BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2 (.inl ν)) (la', G') := continuousAt_pi.2 fun ν => BB_cont hFc hs' (.inl ν)
    refine continuousAt_pi.2 fun ν => ?_
    have c1 : ContinuousAt (fun P : I → EV (r + 5) => ((fun i => (mP D.ka D.δ (P i), (la' i).2) : I → FV r × ℝ), G')) P1 :=
      (continuousAt_pi.2 fun i => ((continuousAt_pi.1 cm) i).prodMk continuousAt_const).prodMk continuousAt_const
    have e : ((fun i => (mP D.ka D.δ (P1 i), (la' i).2) : I → FV r × ℝ), G') = (la', G') := by
      refine Prod.ext (funext fun i => Prod.ext (m1 i) rfl) rfl
    have c2 := ContinuousAt.comp (g := fun x : (I → FV r × ℝ) × (I → FF r) => BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2 (.inl ν)) (f := fun P : I → EV (r + 5) => ((fun i => (mP D.ka D.δ (P i), (la' i).2) : I → FV r × ℝ), G')) (x := P1) (by rw [e]; exact BB_cont hFc hs' (.inl ν)) c1
    exact Vc_cont.continuousAt.comp c2
  -- near P1
  have nz : ∀ᶠ P in 𝓝 P1, ∀ i, fo (P i) w0 ≠ 0 ∧ fo (P i) one1 ≠ 0 := eventually_all.2 fun i =>
    ((cft i w0).eventually (isOpen_ne.mem_nhds (nz1 i).1)).and ((cft i one1).eventually (isOpen_ne.mem_nhds (nz1 i).2))
  have cHt : ContinuousAt (fun x : (I → FV r × ℝ) × (I → FF r) => D.ht (BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2)) (la', G') :=
    ContinuousAt.comp (g := D.ht) (f := fun x : (I → FV r × ℝ) × (I → FF r) => BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2) (ht_cont D fun j => (W.z4 _).ne') (continuousAt_pi.2 fun a => BB_cont hFc hs' a)
  have nb : ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la', G'), ∀ j, |D.ht (BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2) j - Z1 j| ≤ η := by
    have := cHt.eventually (Metric.closedBall_mem_nhds _ η0)
    filter_upwards [this] with x hx j
    exact (dist_pi_le_iff η0.le).1 (Metric.mem_closedBall.1 hx) j
  have Ab : Abs o bz pn' ht' core' :=
    { po := fun j Z => by show du _ ⬝ᵥ Vc r one1 = 1; rw [du_dot, ev_one]
      pc := fun j => du_ev_cont continuous_const continuous_const continuous_const continuous_id continuous_const
      hi := fun j g Z hg => by
        obtain ⟨g, rfl⟩ := (Vc r).surjective g
        rw [bzd] at hg
        show LL ((Vc r).symm (Vc r g)) _ _ _ = Z ↔ du _ ⬝ᵥ _ = 0
        rw [LinearEquiv.symm_apply_apply, du_dot, ev_LL hg.ne', mul_eq_zero, sub_eq_zero]
        exact ⟨fun e => .inr e.symm, fun e => (e.resolve_left hg.ne').symm⟩
      hc := fun j g hg => by
        obtain ⟨g, rfl⟩ := (Vc r).surjective g
        rw [bzd] at hg
        exact ContinuousAt.comp (g := fun b : FF r => LL b (D.x0 j) (D.z0 j) (D.s0 j)) (f := (Vc r).symm) (by rw [LinearEquiv.symm_apply_apply]; exact LL_cont hg.ne' _ _ _) Vc_symm_cont.continuousAt
      cc := fun k => continuous_iff_continuousAt.2 fun H => Vc_cont.continuousAt.comp (ContinuousAt.comp (g := fun Z => D.core Z k) (f := cl) (core_cont hf (box _ (cl1 H)).1 k) clc.continuousAt) }
  have good : ∀ᶠ g in 𝓝 (cA o (wf P1) P1 G1), PT bz pn' ht' core' D.q (fun j k => D.pin Z1 j (D.core Z1 k) = 0) g := by
    have t : Tendsto (fun g : V ⊕ I → EV (r + 5) => fun a => (Vc r).symm (g a)) (𝓝 (cA o (wf P1) P1 G1)) (𝓝 b1) := by
      have cs : Continuous fun g : V ⊕ I → EV (r + 5) => fun a => (Vc r).symm (g a) := continuous_pi fun a => Vc_symm_cont.comp (continuous_apply a)
      have := cs.tendsto (cA o (wf P1) P1 G1)
      rw [g1e] at this ⊢
      simpa only [LinearEquiv.symm_apply_apply] using this
    have nb2 : ∀ᶠ b in 𝓝 b1, ∀ j, |D.ht b j - Z1 j| ≤ η := by
      have := (ht_cont D (b := b1) fun j => (W.z4 _).ne').eventually (Metric.closedBall_mem_nhds _ η0)
      filter_upwards [this] with x hx j
      exact (dist_pi_le_iff η0.le).1 (Metric.mem_closedBall.1 hx) j
    filter_upwards [t.eventually ((sign_near D hf W).and nb2)] with g hg
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hg
    obtain ⟨b, rfl⟩ : ∃ b : V ⊕ I → FF r, g = fun a => Vc r (b a) := ⟨fun a => (Vc r).symm (g a), funext fun a => (LinearEquiv.apply_symm_apply _ _).symm⟩
    simp only [LinearEquiv.symm_apply_apply] at h1 h2 h3 h4
    refine ⟨fun j => by rw [bzd]; exact h1 _, fun j k => ?_, fun j a => ?_⟩
    · rw [hhA]
      show 0 ≤ du _ ⬝ᵥ Vc r (D.core (cl (D.ht b)) k) ∧ (du _ ⬝ᵥ Vc r (D.core (cl (D.ht b)) k) = 0 ↔ _)
      rw [cl2 _ h4, du_dot]; exact h2 j k
    · rw [hhA]
      show 0 ≤ du _ ⬝ᵥ Vc r (b a) ∧ (du _ ⬝ᵥ Vc r (b a) = 0 ↔ _)
      rw [du_dot]; exact h3 j a
  have nn : ∀ n : EV (r + 5), n ≠ 0 → (∀ v, 0 ≤ n ⬝ᵥ lA ht' D.q core' (cA o (wf P1) P1 G1) v) → fo n ≠ 0 ∧ ∀ v, 0 ≤ fo n (xL D F la' G' v) := fun n n0 h => ⟨fun e => n0 (fo_inj (by rw [e]; ext <;> simp [fo_app])), fun v => by have := h v; rw [x1e] at this; exact this⟩
  have key := thin (o := o) (b := bz) (h0 := h0) (pn := pn') (ht := ht') (core := core') (q := D.q) (T := fun j k => D.pin Z1 j (D.core Z1 k) = 0) Ab
    (fun j => ⟨.inr (.inr (.inr (j, 0))), pin_own D Z1 j 0⟩) sur (wf := wf) (c := c) (P1' := P1) (P1 := P1) (G1 := G1) hP1
    (fun P d => by
      funext ν
      show Vc r (wv D.ka D.δ (F fun e => mP D.ka D.δ (P e + d e • du evq)) ν) = Vc r (wv D.ka D.δ (F fun e => mP D.ka D.δ (P e)) ν)
      simp only [mP_h0])
    hw hc good
    (fun e => by show 0 < fo (P1 e) one1; rw [o1]; exact hs e)
    (fun e k => by rw [cr1, P1v]; exact mul_pos (hs e) (W.w1r e k))
    (fun n n0 h => by
      obtain ⟨h1, h2⟩ := nn n n0 h
      obtain ⟨l, x, X, z, Z, s, l0, e, hx, hz, hs1, hcol⟩ := st_points D hf.hn hf.hH Z1 h1 fun k => h2 (.inl k)
      obtain ⟨j0, hj⟩ := one_pin hf W.rim (z := z) (Z' := Z) (s := s) hx hcol fun j i => W.w4 j i x X z Z s hx hz hs1
      refine ⟨j0, fun k hk0 H H' eH => ?_⟩
      rw [cr1] at hk0
      have hk0 : fo n (D.core Z1 k) = 0 := hk0
      rw [e, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hk0
      exact congrArg (Vc r) (hj k (hk0.resolve_left l0.ne') (cl H) (cl H') (box _ (cl1 H)).2 (box _ (cl1 H')).2 (by show max _ (min _ (H j0)) = max _ (min _ (H' j0)); rw [eH])))
    (fun e ν => by
      show 0 ≤ fo (P1 e) (wv D.ka D.δ (F fun e => mP D.ka D.δ (P1 e)) ν)
      rw [mfun]; unfold wv; rw [Pv_Lam0 hk hd (hs' e)]; exact (SP1.tab e ν).1)
    (fun e e' ne => by
      have := congrFun g1e (.inr e')
      have this : gA o (P1 e') (G1 e') = Vc r (b1 (.inr e')) := this
      rw [this, P1v]; exact mul_pos (hs e) (W.gr e e' ne))
    (fun e => by
      obtain ⟨ν, -, hν⟩ := SP1.two e (Classical.arbitrary V)
      refine ⟨ν, ?_⟩
      show fo (P1 e) (wv D.ka D.δ (F fun e => mP D.ka D.δ (P1 e)) ν) = 0
      rw [mfun]; unfold wv; rw [Pv_Lam0 hk hd (hs' e)]; exact (SP1.tab e ν).2.2 hν)
    (by
      have := cm'.eventually hF
      filter_upwards [this, nz] with P hP hn e ν h
      have h : fo (P1 e) (wv D.ka D.δ (F fun e => mP D.ka D.δ (P1 e)) ν) = 0 := h
      rw [mfun] at h; unfold wv at h; rw [Pv_Lam0 hk hd (hs' e)] at h
      have i1 := (SP1.tab e ν).2.1 h
      show fo (P e) (wv D.ka D.δ (F fun e => mP D.ka D.δ (P e)) ν) = 0
      unfold wv; rw [fo_Lam0 _ _ (hn e).1, (hP.tab e ν).2.2 i1, mul_zero])
    (fun n n0 h e e' h1 h2 => by
      obtain ⟨q1, q2⟩ := nn n n0 h
      have g : ∀ e, gA o (P1 e) (G1 e) = Vc r (b1 (.inr e)) := fun e => congrFun g1e (.inr e)
      rw [g] at h1 h2
      exact one _ q1 q2 e e' h1 h2)
    (by
      let τ : (I → EV (r + 5)) × (I → EV (r + 5)) → A × (I → FF r) := fun x => (pp fun e => mP D.ka D.δ (x.1 e), fun i => (Vc r).symm (x.2 i) - evq ((Vc r).symm (x.2 i)) • one1)
      have τ1 : τ (P1, G1) = (a', G') := by
        refine Prod.ext ppa (funext fun i => ?_)
        show (Vc r).symm (Vc r (G' i)) - _ • one1 = _
        rw [LinearEquiv.symm_apply_apply, hG, zero_smul, sub_zero]
      have cq : Continuous (evq (r := r)) := evq.continuous_of_finiteDimensional
      have cτ : ContinuousAt τ (P1, G1) := by
        refine ContinuousAt.prodMk (ContinuousAt.comp (g := fun P : I → EV (r + 5) => pp fun e => mP D.ka D.δ (P e)) (f := Prod.fst) cpp continuousAt_fst) (Continuous.continuousAt (continuous_pi fun i => ?_))
        have c1 : Continuous fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => (Vc r).symm (x.2 i) := Vc_symm_cont.comp ((continuous_apply i).comp continuous_snd)
        exact c1.sub ((cq.comp c1).smul continuous_const)
      have t : Tendsto τ (𝓝 (P1, G1)) (𝓝 (a', G')) := by rw [← τ1]; exact cτ
      have t2 : Tendsto (fun x => ((lamt (τ x).1 : I → FV r × ℝ), (τ x).2)) (𝓝 (P1, G1)) (𝓝 (la', G')) := by
        have a := (ContinuousAt.comp (g := fun y : A × (I → FF r) => (lamt y.1, y.2)) (f := τ) (x := (P1, G1)) (by
          rw [τ1]; exact (ContinuousAt.comp (g := lamt) (f := Prod.fst) hl continuousAt_fst).prodMk continuousAt_snd) cτ)
        unfold ContinuousAt at a
        simp only [Function.comp_def, τ1] at a
        exact a
      have t3 : ∀ᶠ x : (I → EV (r + 5)) × (I → EV (r + 5)) in 𝓝 (P1, G1), (∀ i, (lamt (τ x).1 i).1 = mP D.ka D.δ (x.1 i)) ∧ (∀ i, fo (x.1 i) w0 ≠ 0) ∧ ∀ i, D.K0 + (lamt (τ x).1 i).2 ≠ 0 := by
        have fs : Tendsto Prod.fst (𝓝 (P1, G1)) (𝓝 P1) := continuousAt_fst
        have b1 := fs.eventually (cm'.eventually pm)
        have b2 := fs.eventually nz
        have b3 : ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la', G'), ∀ i, D.K0 + (x.1 i).2 ≠ 0 := eventually_all.2 fun i => by
          have : ContinuousAt (fun x : (I → FV r × ℝ) × (I → FF r) => D.K0 + (x.1 i).2) (la', G') := (continuous_const.add (continuous_snd.comp ((continuous_apply i).comp continuous_fst))).continuousAt
          exact this.eventually (isOpen_ne.mem_nhds (hs' i))
        filter_upwards [b1, b2, t2.eventually b3] with x h1 h2 h3
        exact ⟨h1, fun i => (h2 i).1, h3⟩
      filter_upwards [t.eventually mat, t2.eventually nb, t3] with x hx hb h3 S
      obtain ⟨h3, h4, h5⟩ := h3
      -- the member of the thin family has the parameter lamt (pp m)
      have q0 : ∀ i, thA h0 c x.1 i = x.1 i + c x.1 i • du evq := fun i => rfl
      have qw : ∀ i, fo (thA h0 c x.1 i) w0 = fo (x.1 i) w0 := fun i => by rw [q0, fo_h0w]
      have qo : ∀ i, fo (thA h0 c x.1 i) one1 = fo (x.1 i) w0 * (D.K0 + (lamt (τ x).1 i).2) := fun i => by rw [q0, fo_h0o]; show _ + (_ - _) = _; rw [add_sub_cancel]
      have ql : (fun i => lP D.ka D.δ D.K0 (thA h0 c x.1 i)) = lamt (τ x).1 := funext fun i => by
        refine Prod.ext ?_ ?_
        · show mP _ _ _ = _; rw [q0, mP_h0, h3]
        · show fo _ one1 / fo _ w0 - _ = _; rw [qw, qo, mul_div_cancel_left₀ _ (h4 i)]; ring
      have qA := hcA (thA h0 c x.1) x.2 fun i => ⟨by rw [qw]; exact h4 i, by rw [qo]; exact mul_ne_zero (h4 i) (h5 i)⟩
      have qB : cA o (wf (thA h0 c x.1)) (thA h0 c x.1) x.2 = fun a => Vc r (BB D.ka D.δ D.K0 (F fun i => (lamt (τ x).1 i).1) (lamt (τ x).1) (τ x).2 a) := by
        rw [qA, ql, show (fun i => (lP D.ka D.δ D.K0 (thA h0 c x.1 i)).1) = fun i => (lamt (τ x).1 i).1 from funext fun i => congrArg Prod.fst (congrFun ql i)]
        funext a
        rcases a with ν | i
        · rfl
        · show Vc r (gi _ _ _ _ _) = Vc r (gi _ _ _ _ ((Vc r).symm (x.2 i) - _ • one1)); rw [gi_shift]
      rw [x1e, qB, hlA _ hb]
      have li : ∀ y : Kn D ⊕ (V ⊕ I) → FF r, LinearIndependent ℝ (fun a : S => Vc r (y a)) ↔ LinearIndependent ℝ (fun a : S => y a) := fun y => LinearMap.linearIndependent_iff (Vc r).toLinearMap (LinearEquiv.ker _)
      exact (li _).trans ((hx (fun i => by show evq (_ - _ • one1) = 0; rw [map_sub, map_smul, evq_one, smul_eq_mul, mul_one, sub_self]) S).trans (li _).symm))
  -- back to the list
  have cP : ContinuousAt (fun (la : I → FV r × ℝ) i => Pv D.ka D.δ D.K0 (la i)) la' := continuousAt_pi.2 fun i => ContinuousAt.comp (g := Pv D.ka D.δ D.K0) (f := fun la : I → FV r × ℝ => la i) (Pv_cont (hs' i)) (continuous_apply i).continuousAt
  have cG : ContinuousAt (fun la : I → FV r × ℝ => (la, G')) la' := continuousAt_id.prodMk continuousAt_const
  have cx : ContinuousAt (fun la : I → FV r × ℝ => xL D F la G') la' := continuousAt_pi.2 fun u => by
    rcases u with k | a
    · exact ContinuousAt.comp (g := fun Z => D.core Z k) (f := fun la : I → FV r × ℝ => D.ht (BB D.ka D.δ D.K0 (F fun i => (la i).1) la G')) (core_cont hf W.rim k)
        (ContinuousAt.comp (g := fun x : (I → FV r × ℝ) × (I → FF r) => D.ht (BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2)) (f := fun la : I → FV r × ℝ => (la, G')) cHt cG)
    · exact ContinuousAt.comp (g := fun x : (I → FV r × ℝ) × (I → FF r) => BB D.ka D.δ D.K0 (F fun i => (x.1 i).1) x.1 x.2 a) (f := fun la : I → FV r × ℝ => (la, G')) (BB_cont hFc hs' a) cG
  have e5 : ∀ᶠ la : I → FV r × ℝ in 𝓝 la', ∀ i, D.K0 + (la i).2 ≠ 0 := eventually_all.2 fun i => by
    have : ContinuousAt (fun la : I → FV r × ℝ => D.K0 + (la i).2) la' := (continuous_const.add (continuous_snd.comp (continuous_apply i))).continuousAt
    exact this.eventually (isOpen_ne.mem_nhds (hs' i))
  filter_upwards [cx.eventually (st_pattern (xL D F la' G') (xL_span D hf F la' G') (xL_pos D W)), cP.eventually key, e5, cG.eventually nb] with la h1 h2 h3 h4
  refine h1 fun ψ hψ => ?_
  have qx : lA ht' D.q core' (cA o (wf fun i => Pv D.ka D.δ D.K0 (la i)) (fun i => Pv D.ka D.δ D.K0 (la i)) G1) = fun v => Vc r (xL D F la G' v) := by
    have l1 : (fun i => lP D.ka D.δ D.K0 (Pv D.ka D.δ D.K0 (la i))) = la := funext fun i => lP_Pv hk hd (h3 i)
    rw [hcA _ G1 fun i => ⟨by rw [Pv_w0 (h3 i)]; exact one_ne_zero, by rw [Pv_one]; exact h3 i⟩, show (fun i => (lP D.ka D.δ D.K0 (Pv D.ka D.δ D.K0 (la i))).1) = fun i => (la i).1 from funext fun i => congrArg Prod.fst (congrFun l1 i), l1,
      show (fun i => (Vc r).symm (G1 i)) = G' from funext fun i => LinearEquiv.symm_apply_apply _ _, hlA _ h4]; rfl
  obtain ⟨n', n0, hn'⟩ := h2 (du ψ) (by
    rw [x1e]
    refine ⟨fun e => hψ.1 (by rw [← fo_du ψ, e]; ext <;> simp [fo_app]), fun v => by rw [du_dot]; exact hψ.2.1 v, fun w hw => ?_⟩
    obtain ⟨c, e⟩ := hψ.uniq (φ := fo w) fun v hv => hw v (by rw [du_dot]; exact hv)
    refine ⟨c, fo_inj ?_⟩
    refine LinearMap.ext fun v => ?_
    rw [e, LinearMap.smul_apply, fo_smul, fo_du, smul_eq_mul])
  refine rk_ker (ψ := fo n') (fun e => n0 (fo_inj (by rw [e]; ext <;> simp [fo_app]))) ?_
  rintro _ ⟨u, hu, rfl⟩
  have := hn' u (by rw [x1e, du_dot]; exact hu)
  rw [qx] at this; exact this

end thin

section stars

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : E ≃ₗ[ℝ] ℝ × FV r × ℝ)

/-- a form on the coordinates (c,f,t) as a form on E -/
noncomputable def cf (φ : ℝ × FV r × ℝ →ₗ[ℝ] ℝ) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (φ.comp B.toLinearMap)

theorem cf_app (φ : ℝ × FV r × ℝ →ₗ[ℝ] ℝ) (v : ℝ × FV r × ℝ) : cf B φ (B.symm v) = φ v := by simp [cf]

/-- the form h^0 of the star: h^0 ∘ B = -t -/
noncomputable def hz : E →L[ℝ] ℝ := cf B (-(LinearMap.snd ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ)))

theorem hz_app (v : ℝ × FV r × ℝ) : hz B (B.symm v) = -v.2.2 := by unfold hz; rw [cf_app]; rfl

/-- the parameter (m,s) of a form q with q∘B = a (c + m.f + s t) -/
noncomputable def par (q : E →L[ℝ] ℝ) : FV r × ℝ :=
  ((fun k => q (B.symm (0, (Pi.single k 1, 0), 0)) / q (B.symm (1, 0, 0)), fun j => q (B.symm (0, (0, Pi.single j 1), 0)) / q (B.symm (1, 0, 0))), q (B.symm (0, 0, 1)) / q (B.symm (1, 0, 0)))

variable {I : Type}

/-- λ~(p) = the parameter of the star (h^0; p + c(p) h^0) -/
noncomputable def lamt (c : (I → E →L[ℝ] ℝ) → I → ℝ) (p : I → E →L[ℝ] ℝ) (i : I) : FV r × ℝ := par B (p i + c p i • hz B)

/-- the form with the coordinates a (c + m.f + s t) -/
noncomputable def qf (a : ℝ) (m : FV r) (s : ℝ) : E →L[ℝ] ℝ :=
  a • (cf B (LinearMap.fst ℝ ℝ (FV r × ℝ)) + ∑ k, m.1 k • cf B (LinearMap.proj k ∘ₗ LinearMap.fst ℝ (Fin 3 → ℝ) (Fin r → ℝ) ∘ₗ LinearMap.fst ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ))
    + ∑ j, m.2 j • cf B (LinearMap.proj j ∘ₗ LinearMap.snd ℝ (Fin 3 → ℝ) (Fin r → ℝ) ∘ₗ LinearMap.fst ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ)) + s • cf B (LinearMap.snd ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ)))

theorem qf_app (a : ℝ) (m : FV r) (s : ℝ) (v : ℝ × FV r × ℝ) : qf B a m s (B.symm v) = a * (v.1 + ∑ k, m.1 k * v.2.1.1 k + ∑ j, m.2 j * v.2.1.2 j + s * v.2.2) := by
  unfold qf
  simp [cf_app, ContinuousLinearMap.sum_apply]; ring

theorem qf_cont (a s : ℝ) : Continuous fun m : FV r => qf B a m s := by
  have c1 : Continuous fun m : FV r => ∑ k, m.1 k • cf B (LinearMap.proj k ∘ₗ LinearMap.fst ℝ (Fin 3 → ℝ) (Fin r → ℝ) ∘ₗ LinearMap.fst ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ)) :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_fst).smul continuous_const
  have c2 : Continuous fun m : FV r => ∑ j, m.2 j • cf B (LinearMap.proj j ∘ₗ LinearMap.snd ℝ (Fin 3 → ℝ) (Fin r → ℝ) ∘ₗ LinearMap.fst ℝ (FV r) ℝ ∘ₗ LinearMap.snd ℝ ℝ (FV r × ℝ)) :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_snd).smul continuous_const
  exact (((continuous_const.add c1).add c2).add continuous_const).const_smul a

theorem par_hz (q : E →L[ℝ] ℝ) (d : ℝ) : par B (q + d • hz B) = ((par B q).1, (par B q).2 - d / q (B.symm (1, 0, 0))) := by
  unfold par
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hz_app, smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp
  · simp
  · simp; ring

theorem par_qf {a : ℝ} (ha : a ≠ 0) (m : FV r) (s : ℝ) : par B (qf B a m s) = (m, s) := by
  unfold par; simp only [qf_app]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext k; simp [Pi.single_apply, ha]
  · funext j; simp [Pi.single_apply, ha]
  · simp [ha]

theorem qf_par {q : E →L[ℝ] ℝ} (h : q (B.symm (1, 0, 0)) ≠ 0) : qf B (q (B.symm (1, 0, 0))) (par B q).1 (par B q).2 = q := by
  ext v
  obtain ⟨⟨c, ⟨f, g⟩, t⟩, rfl⟩ := B.symm.surjective v
  rw [qf_app]
  have e : ((c, (f, g), t) : ℝ × FV r × ℝ) = c • (1, 0, 0) + ∑ k, f k • (0, (Pi.single k 1, 0), 0) + ∑ j, g j • (0, (0, Pi.single j 1), 0) + t • (0, 0, 1) := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
    · simp [Prod.fst_sum]
    · funext k; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    · funext k; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, par, mul_add, Finset.mul_sum]
  have q2 : ∀ x y : ℝ, q (B.symm (1, 0, 0)) * (x / q (B.symm (1, 0, 0)) * y) = y * x := fun x y => by field_simp
  simp only [q2]; ring

/-- let (p',G') be near the start values, and suppose that the set of the independent subsets of x(λ~(p),G), as sets of names, is constant for (p,G) near (p',G'). Then the pattern of x(λ,G') is constant for all λ near λ' = λ~(p').
HAND PROOF. `st_thin_gen` with A = the lists p of forms on E. A continuous choice of p'' with given vectors m^i is p''_i = a_i (c + m^i.f + s_i t), where a_i and s_i belong to p'_i. It is p' for the vectors of p', and the vectors m^i of λ~(p'') are the given ones, because a multiple of h^0 changes s_i° only.
FIDELITY. E is a real space of finite dimension with the linear coordinates B = (c,f,t) of the paper, h^0 = -t; p' has positive coefficients at c; the function c(p) is continuous at p'. "Near the start values" enters by the facts of the window that hold there: (W1), (W2), (W4) and the signs of the g_i (`WinAt`), st:onecut (`one`; proved near the start values in `onecut_all`), the polytope facts for Φ near λ' (`StarPoly`), F continuous (the vertices are regular functions of the m^i), and the fixed choices for the pins (`Fix`; each element of B has a pin). Constant pattern: x(λ,G') and x(λ',G') have the same pattern (`SamePat`) for all λ in a neighbourhood of λ'. -/
theorem st_thin [Finite I] {V J : Type} [Fintype V] [Finite J] (D : LD r (V ⊕ I) J) (hf : D.Fix) (hk : D.ka ≠ 0) (hd : D.δ ≠ 0) (sur : Function.Surjective D.q) {inc : V → I → Prop} {F : (I → FV r) → V → FV r}
    {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p' : I → E →L[ℝ] ℝ} {G' : I → FF r} (hc : ContinuousAt c p') (hp : ∀ i, 0 < p' i (B.symm (1, 0, 0)))
    (hF : ∀ᶠ m in 𝓝 (fun i => (lamt B c p' i).1), StarPoly m (F m) inc) (hFc : ContinuousAt F fun i => (lamt B c p' i).1) (hs : ∀ i, 0 < D.K0 + (lamt B c p' i).2)
    (hG : ∀ i, evq (G' i) = 0) (W : WinAt D (lamt B c p') (BB D.ka D.δ D.K0 (F fun i => (lamt B c p' i).1) (lamt B c p') G'))
    (one : ∀ ψ : FF r →ₗ[ℝ] ℝ, ψ ≠ 0 → (∀ u, 0 ≤ ψ (xL D F (lamt B c p') G' u)) → ∀ i k, ψ (xL D F (lamt B c p') G' (.inr (.inr i))) = 0 → ψ (xL D F (lamt B c p') G' (.inr (.inr k))) = 0 → i = k)
    (mat : ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p', G'), (∀ i, evq (y.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
      LinearIndependent ℝ (fun u : S => xL D F (lamt B c y.1) y.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt B c p') G' u)) :
    ∀ᶠ la in 𝓝 (lamt B c p'), SamePat (xL D F la G') (xL D F (lamt B c p') G') := by
  have pn := fun i => (hp i).ne'
  have m1 : ∀ p i, (lamt B c p i).1 = (par B (p i)).1 := fun p i => by unfold lamt; rw [par_hz]
  have hl : ContinuousAt (lamt B c) p' := by
    refine continuousAt_pi.2 fun i => ?_
    have cv : ∀ v : E, ContinuousAt (fun p : I → E →L[ℝ] ℝ => (p i + c p i • hz B) v) p' := fun v => by
      have a : ContinuousAt (fun p : I → E →L[ℝ] ℝ => p i v) p' := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (continuous_apply i)).continuousAt
      exact a.add (((continuousAt_pi.1 hc) i).mul continuousAt_const)
    have ne : (p' i + c p' i • hz B) (B.symm (1, 0, 0)) ≠ 0 := by
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hz_app]; simpa using pn i
    refine ContinuousAt.prodMk (ContinuousAt.prodMk (continuousAt_pi.2 fun k => ?_) (continuousAt_pi.2 fun j => ?_)) ?_
    · exact (cv _).div (cv _) ne
    · exact (cv _).div (cv _) ne
    · exact (cv _).div (cv _) ne
  refine st_thin_gen D hf hk hd sur hF hFc hs hl ⟨fun m i => qf B (p' i (B.symm (1, 0, 0))) (m i) (par B (p' i)).2, ?_, ?_, Eventually.of_forall fun m i => ?_⟩ hG W one mat
  · exact (continuous_pi fun i => (qf_cont B _ _).comp (continuous_apply i)).continuousAt
  · funext i; beta_reduce; rw [m1]; exact qf_par B (pn i)
  · rw [m1, par_qf B (pn i)]

end stars

end PaperM
