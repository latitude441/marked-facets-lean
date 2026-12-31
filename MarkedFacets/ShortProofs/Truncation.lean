/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.Truncation
public import Library.MarkedFacetSteps.Prism
public import Library.TwoPolygonsJoint.Frames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. X_y is a prepared family (Step 7.a) with facet forms l_G. For a face τ let α_τ be the sum of the l_G with G ⊇ τ, and let τ_𝒜 = τ ∩ |𝒜|. For
numbers e_0, …, e_(D-1) > 0 and e_D = 0 put W_τ = α_τ - e_(dim τ) α_(τ_𝒜) for the proper non-empty faces τ ∉ 𝒜, and let X'_y be the set where all W_τ
≥ 0 and l_F ≥ 0 for the marked F. If the e_i are small and each is small against the one before it, X'_y ⊆ X_y is a d-polytope with a lattice that
does not depend on y; its vertices are the marked ones and one u_φ for each complete flag φ = (τ_0 < … < τ_D) of proper faces with τ_0 ∉ 𝒜; the marked
facets are facets of X'_y; and X'_y is a carrier.

Set e_(-1) = 1. What is used of the numbers is e_i ≤ t e_(i-1) for all i, with one t < 1 that is small, locally uniformly in y. For example e_i =
t^(i+1). All smallness conditions below are first-order over the rationals, so one regular function K(y) ≥ 1 with t = 1/K(y) serves for all of them.

(1) Each original facet inequality follows from the new ones, so X' ⊆ X. A marked vertex a satisfies W_τ(a) = 0 if a ∈ τ, and α_τ(a) > t α_(τ_𝒜)(a),
so W_τ(a) > 0, if a ∉ τ and t is small. So the marked vertices are in X' with W_τ tight exactly for the incident τ, and the marked facets stay as they
are.

(2) The tight indices form a chain. Let W_σ = W_τ = 0 at a point of X' outside |𝒜|, with σ, τ incomparable, and let ρ = σ ∩ τ, of dimension i. On X
there is a bound α_ρ ≤ C (α_σ + α_τ): compare at the vertices, where a common zero of α_σ and α_τ lies in ρ. Also ρ_𝒜 ⊆ σ_𝒜 ∩ τ_𝒜. So e_i α_(ρ_𝒜) ≤
α_ρ ≤ 2 C e_(i+1) α_(ρ_𝒜) ≤ 2 C t e_i α_(ρ_𝒜), where the first inequality is W_ρ ≥ 0, or is clear if ρ ∈ 𝒜 or ρ is empty. The number α_(ρ_𝒜) is
positive at the point, which is outside |𝒜|. So 2Ct ≥ 1, impossible for small t. So each vertex of X' that is not marked belongs to a complete flag,
and the flag starts with an unmarked vertex.

(3) The vertex of a flag. Take v_0 = τ_0 and v_i ∈ τ_i outside τ_(i-1). These vertices span τ_D. A point on W_(τ_D) = α_(τ_D) = 0 is x = Σ_j e_(j-1)
b_j v_j. Divide W_(τ_i)(x) = 0 by e_i. The ratios of the e's are at most t, and at t = 0 the equation is b_(i+1) α_(τ_i)(v_(i+1)) = b_0
α_((τ_i)_𝒜)(v_0), where both α are positive. So for small t the system is invertible, and it has a solution with all b_j positive, regular in y. A
proper face of dimension k that is not in the flag misses some v_j with j ≤ k, because v_0, …, v_k span τ_k. So its α has the positive term e_(j-1)
b_j α(v_j), and the subtraction in W is at most a constant times e_k ≤ t e_(j-1). So this W is positive at x. So exactly the d forms of the flag are
tight at x, they are independent, and x is a simple vertex of X'. Each W_τ occurs in such a flag, because τ has an unmarked vertex by (i) of the
preparation. So each W_τ gives a facet, the lattice is the one listed, and this is (P1).

(4) (P2). Two flags that differ in one face give two vertices of X' with d - 1 common independent forms, so they are neighbours. Any two flags of a
polytope are joined by such changes. So the flags that start at one unmarked vertex are connected with each other, by the changes in its vertex
figure. An edge with unmarked ends joins a flag at the one end with a flag at the other. By (ii) of the preparation the graph of the unmarked vertices
is connected. So the set V_0 of all u_φ is connected.

(5) (P3). At a marked vertex a of the marked facet F take an edge E of X with E ∩ F = {a}. By (i) E_𝒜 = {a}, so W_E = α_E - e_1 α_a. This form and the
original forms at a other than l_F give l_F, because F does not contain E. The facets of these forms meet V_0. So the forms of the facets at a that
meet V_0 have full rank d.

=== STATEMENTS
* Tr.trunc : for D ≥ 3, any basic set S with a point, a regular family of cones over (D+1)-polytopes with vertices x, facet forms l and one table T,
  marked facets Mk that have no common vertex in pairs, with (i) of the preparation (`one`) and an edge with two unmarked ends (`two`), there is a
  regular K ≥ 1 such that a regular list e with e_(-1) = 1, e_D = 0, all other e_i > 0 and K e_i ≤ e_(i-1) exists, and for each such list: `TopFam`,
  that is X'_y has exactly the vertices `Xv` (the marked ones and the u_φ) and the facet forms `Wf` (the W_τ and the l_F), regular in y, with the
  table `Tb` that does not depend on y, and (P1), (P2), (P3); X' ⊆ X; and the faces of the marked facets are faces of X'. Differences from the paper:
  S is any basic set and not only a closed one; the statement is for each admissible list e and not only for one choice of small functions; that the
  e_i can have the paper's form 1/(C(1 + |y|²)^N) is the step on small functions and is not a part of this statement; the connected graph in (ii) is
  not a hypothesis, because it follows from (i) for the prepared family. In Lean the index is shifted: `e r` is e_(r-1).
* Tr.prep_trunc : Step 7.b after Step 7.a. Each regular family of polytopes in R^(D+1) with one lattice over a non-empty basic set and with pairwise
  disjoint marked facets has a preparation and a list e such that the truncated family is a carrier family with the listed vertices and facets. Step
  7.a is used in the form of the library.
How the text is formal: polytopes are pointed cones in R^(D+2). "Small, locally uniformly in y" is an argument by compactness: the ratios e_i/e_(i-1)
are bounded variables in [0, t], the solutions b are scaled to norm 1, and there is no violation at t = 0. For a set S that is not closed the proof
passes to the closed model with one more coordinate z and the equation z ∏ h = 1, and for coordinates that occur in no equation and in no coordinate
of the family it sets them equal to 0. No hypothesis is added.
-/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace MarkedFacetsShort.Truncation.Tr

open PT4.Dm
open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty cover diamond rk_mono zero_span)
open PT4.Mk (Cov inter_face eq_of_rk coatom dec two)
open PT4.Au (Fl Adj flag_conn)
open PT4.Fac (fcv US Ed)
open PT4.Fp (Reg)
open PT4.Jc (Edg TopFam)
open PT4.Fa (Reg.dot Reg.inv Reg.iv Reg.one Reg.zero)
open PL.M6.Trunc (sdt Zf Fa mA InA al Nm Tb Wf Vx al_dot al_nn al_anti al_ge al_in al_pos al_fac sig0 R1 uu mul_iv stp spz low fa_vf v0 v1 ru vfac fac_ne fac_le rfac in_fac flg_fl ofFl fl_mono flag2 nbr inA_face Xv nm flg_rk tb_nm r1_eq flq free flr edg sg_x fnm p1 bdd al_reg col rk_const mk_face prep_hyp Ep flg_mono)
open PLM3 (Small)

abbrev Flg {V Φ : Type} (T : Φ → V → Prop) (Mk : Set Φ) (D : ℕ) := PL.M6.Trunc.Flg T Mk D

/-! ## 1. from "no violation at ε = 0" to a small function -/
section small

open PT4.Jc (Dn DF)

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {ι : Type} [Fintype ι]

/-- a term in y, ε and the bound variables q: continuous and definable over the real algebraic numbers -/
structure NF (g : Basic E0 H0 → ℝ → (ι → ℝ) → ℝ) : Prop where
  c : Continuous fun x : Basic E0 H0 × ℝ × (ι → ℝ) => g x.1 x.2.1 x.2.2
  d : ∃ g' : ((σ ⊕ Unit) ⊕ ι → ℝ) → ℝ, DF g' ∧ ∀ y e q, g' (Sum.elim (Sum.elim y.1 fun _ => e) q) = g y e q

theorem NF.add {g g' : Basic E0 H0 → ℝ → (ι → ℝ) → ℝ} (h : NF g) (h' : NF g') : NF fun y e q => g y e q + g' y e q :=
  ⟨h.c.add h'.c, by obtain ⟨a, a1, a2⟩ := h.d; obtain ⟨b, b1, b2⟩ := h'.d; exact ⟨_, a1.add b1, fun y e q => by simp only [a2, b2]⟩⟩

theorem NF.mul {g g' : Basic E0 H0 → ℝ → (ι → ℝ) → ℝ} (h : NF g) (h' : NF g') : NF fun y e q => g y e q * g' y e q :=
  ⟨h.c.mul h'.c, by obtain ⟨a, a1, a2⟩ := h.d; obtain ⟨b, b1, b2⟩ := h'.d; exact ⟨_, a1.mul b1, fun y e q => by simp only [a2, b2]⟩⟩

theorem NF.sum {κ : Type} (S : Finset κ) {g : κ → Basic E0 H0 → ℝ → (ι → ℝ) → ℝ} (h : ∀ k, NF (g k)) : NF fun y e q => ∑ k ∈ S, g k y e q :=
  ⟨continuous_finsetSum _ fun k _ => (h k).c, by choose a a1 a2 using fun k => (h k).d; exact ⟨_, DF.sum S a1, fun y e q => by simp only [a2]⟩⟩

theorem NF.rat (r : ℚ) : NF fun (_ : Basic E0 H0) (_ : ℝ) (_ : ι → ℝ) => (r : ℝ) := ⟨continuous_const, _, DF.rat r, fun _ _ _ => rfl⟩

theorem NF.zero : NF fun (_ : Basic E0 H0) (_ : ℝ) (_ : ι → ℝ) => (0 : ℝ) := by simpa using NF.rat (E0 := E0) (H0 := H0) (ι := ι) 0

theorem NF.eps : NF fun (_ : Basic E0 H0) (e : ℝ) (_ : ι → ℝ) => e := ⟨by fun_prop, _, DF.crd (.inl (.inr ())), fun _ _ _ => rfl⟩

theorem NF.var (i : ι) : NF fun (_ : Basic E0 H0) (_ : ℝ) (q : ι → ℝ) => q i := ⟨by fun_prop, _, DF.crd (.inr i), fun _ _ _ => rfl⟩

theorem NF.reg {f : Basic E0 H0 → ℝ} (h : Reg E0 H0 f) : NF fun y (_ : ℝ) (_ : ι → ℝ) => f y := by
  refine ⟨(PT4.Jl.reg_cont h).comp continuous_fst, ?_⟩
  obtain ⟨f', h1, h2⟩ := PT4.Jc.expl_df (.reg h)
  exact ⟨fun z => f' fun i => z (.inl (.inl i)), h1.sub' fun i => Sum.inl (Sum.inl i), fun y e q => h2 y⟩

/-- the value of a regular form at the vector z of bound variables -/
theorem NF.dot {n : ℕ} {f : Basic E0 H0 → EV n} (h : ∀ a, Reg E0 H0 fun y => f y a) (k : Fin n → ι) : NF fun y (_ : ℝ) (q : ι → ℝ) => f y ⬝ᵥ fun i => q (k i) := by
  simp only [dotProduct]; exact NF.sum _ fun i => (NF.reg (h i)).mul (NF.var _)

/-- a violation: a closed definable condition on y, ε and the bound variables -/
structure VS (V : Basic E0 H0 → ℝ → (ι → ℝ) → Prop) : Prop where
  c : IsClosed {x : Basic E0 H0 × ℝ × (ι → ℝ) | V x.1 x.2.1 x.2.2}
  d : ∃ V' : ((σ ⊕ Unit) ⊕ ι → ℝ) → Prop, Dn V' ∧ ∀ y e q, V' (Sum.elim (Sum.elim y.1 fun _ => e) q) ↔ V y e q

theorem VS.le {g g' : Basic E0 H0 → ℝ → (ι → ℝ) → ℝ} (h : NF g) (h' : NF g') : VS fun y e q => g y e q ≤ g' y e q :=
  ⟨isClosed_le h.c h'.c, by obtain ⟨a, a1, a2⟩ := h.d; obtain ⟨b, b1, b2⟩ := h'.d; exact ⟨_, Dn.le a1 b1, fun y e q => by simp only [a2, b2]⟩⟩

theorem VS.and {V V' : Basic E0 H0 → ℝ → (ι → ℝ) → Prop} (h : VS V) (h' : VS V') : VS fun y e q => V y e q ∧ V' y e q :=
  ⟨h.c.inter h'.c, by obtain ⟨a, a1, a2⟩ := h.d; obtain ⟨b, b1, b2⟩ := h'.d; exact ⟨_, a1.and b1, fun y e q => by simp only [a2, b2]⟩⟩

theorem VS.fin {κ : Type} [Finite κ] {V : κ → Basic E0 H0 → ℝ → (ι → ℝ) → Prop} (h : ∀ k, VS (V k)) : VS fun y e q => ∀ k, V k y e q :=
  ⟨by simp only [Set.ofPred_forall]; exact isClosed_iInter fun k => (h k).c, by choose a a1 a2 using fun k => (h k).d; exact ⟨_, Dn.fin a1, fun y e q => by simp only [a2]⟩⟩

theorem VS.triv (p : Prop) : VS fun (_ : Basic E0 H0) (_ : ℝ) (_ : ι → ℝ) => p := ⟨isClosed_const, _, Dn.triv p, fun _ _ _ => Iff.rfl⟩

/-- P holds for all ε below some small function -/
def Below (P : Basic E0 H0 → ℝ → Prop) : Prop := ∃ C N : ℕ, 0 < C ∧ 0 < N ∧ ∀ y : Basic E0 H0, ∀ e : ℝ, 0 < e → e ≤ 1 / ((C : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ N) → P y e

/-- finitely many closed definable violations with bounded variables, none at ε = 0: there is none below some small function. Near one y this is compactness (a limit of violations for y_k → y, ε_k → 0 is a violation at ε = 0); the rest is st:small -/
theorem below_of (cl : IsClosed (Basic E0 H0)) {J : Type} [Finite J] {V : J → Basic E0 H0 → ℝ → (ι → ℝ) → Prop} (hV : ∀ j, VS (V j)) {R : ℝ} (bd : ∀ j y e q, V j y e q → ∀ i, |q i| ≤ R) (h0 : ∀ j y q, ¬ V j y 0 q) :
    Below fun (y : Basic E0 H0) e => ∀ j q, ¬ V j y e q := by
  classical
  choose V' d1 d2 using fun j => (hV j).d
  let G : Set (σ ⊕ Unit → ℝ) := {x | ∀ j, ∀ q : ι → ℝ, ¬ V' j (Sum.elim x q)}
  have sG : PT4.Jc.SAlg G := PT4.Jc.dn_to (Dn.fin fun j => ((d1 j).not).all)
  obtain ⟨C, N, C0, N0, h⟩ := PT4.Jl.smallFun σ _ cl (PT4.Jc.dn_to (PT4.Jc.basic_dn E0 H0)) G sG (fun y0 hy0 => by
    have loc : ∀ᶠ x : Basic E0 H0 × ℝ in 𝓝 (⟨y0, hy0⟩, 0), ∀ q ∈ Metric.closedBall (0 : ι → ℝ) (max R 0), ∀ j, ¬ V j x.1 x.2 q := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun q _ => eventually_all.2 fun j => ?_
      have cc : Continuous fun z : (Basic E0 H0 × ℝ) × (ι → ℝ) => (z.1.1, z.1.2, z.2) := by fun_prop
      exact (((hV j).c.preimage cc).isOpen_compl).mem_nhds (h0 j ⟨y0, hy0⟩ q)
    rw [nhds_prod_eq] at loc
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 loc
    obtain ⟨U, hU, hUA⟩ := mem_nhds_subtype _ _ _ |>.1 hA
    obtain ⟨e0, p0, he⟩ := Metric.eventually_nhds_iff.1 hB
    refine ⟨U, hU, e0, p0, fun y hy e e1 e2 j q k => ?_⟩
    have k : V j ⟨y, hy.2⟩ e q := (d2 j ⟨y, hy.2⟩ e q).1 k
    refine hAB (x := ⟨y, hy.2⟩) (hUA hy.1) (y := e) (he (by rw [Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)) q ?_ j k
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => (bd j _ e q k i).trans (le_max_left _ _))
  exact ⟨C, N, C0, N0, fun y e e0 e1 j q k => h y.1 y.2 e e0 e1 j q ((d2 j y e q).2 k)⟩

theorem Below.and {P Q : Basic E0 H0 → ℝ → Prop} (hP : Below P) (hQ : Below Q) : Below fun y e => P y e ∧ Q y e := by
  obtain ⟨C, N, C0, N0, h⟩ := hP
  obtain ⟨C', N', C0', N0', h'⟩ := hQ
  have le : ∀ (C N C' N' : ℕ), 0 < C → ∀ y : Basic E0 H0, 1 / (((C + C' : ℕ) : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ (N + N')) ≤ 1 / ((C : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ N) := fun C N C' N' C0 y => by
    have a : (1 : ℝ) ≤ 1 + ∑ i, y.1 i ^ 2 := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y.1 i); linarith
    have c0 : (0 : ℝ) < C := by exact_mod_cast C0
    refine one_div_le_one_div_of_le (mul_pos c0 (pow_pos (by linarith) _)) ?_
    push_cast
    exact mul_le_mul (by have : (0 : ℝ) ≤ C' := Nat.cast_nonneg _; linarith) (pow_le_pow_right₀ a (Nat.le_add_right _ _)) (pow_nonneg (by linarith) _) (by positivity)
  refine ⟨C + C', N + N', by omega, by omega, fun y e e0 he => ⟨h y e e0 (he.trans (le C N C' N' C0 y)), h' y e e0 (he.trans ?_)⟩⟩
  rw [add_comm C C', add_comm N N']; exact le C' N' C N C0' y

theorem Below.small {P : Basic E0 H0 → ℝ → Prop} (h : Below P) : ∃ ε : Basic E0 H0 → ℝ, Small ε ∧ ∀ y, P y (ε y) := by
  obtain ⟨C, N, C0, N0, h⟩ := h
  have s : Small (E0 := E0) (H0 := H0) fun y => ((C : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ N)⁻¹ := ⟨C, N, C0, N0, fun _ => rfl⟩
  exact ⟨_, s, fun y => h y _ (s.pos y) (by rw [one_div])⟩

end small

theorem unit1 {n : ℕ} {z : EV n} (z0 : z ≠ 0) : ∃ a : ℝ, 0 < a ∧ (a • z) ⬝ᵥ (a • z) = 1 := by
  have p : 0 < z ⬝ᵥ z := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)) fun k => z0 (dotProduct_self_eq_zero.1 k.symm)
  refine ⟨(Real.sqrt (z ⬝ᵥ z))⁻¹, inv_pos.2 (Real.sqrt_pos.2 p), ?_⟩
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']

theorem coord1 {n : ℕ} {z : EV n} (h : z ⬝ᵥ z ≤ 1) (i : Fin n) : |z i| ≤ 1 := by
  have a : z i * z i ≤ z ⬝ᵥ z := Finset.single_le_sum (f := fun i => z i * z i) (fun i _ => mul_self_nonneg (z i)) (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 (a.trans h)


/-! ## 2. The numbers e_i, their ratios, and the points x = Σ e_(j-1) b_j v_j -/
/-- the product of the ratios r_a, ..., r_(b-1); for r_k = e(k+1) / e(k) it is e(b) / e(a) -/
noncomputable def pr (r : ℕ → ℝ) (a b : ℕ) : ℝ := ∏ k ∈ Finset.Ico a b, r k

theorem pr_same (r : ℕ → ℝ) (a : ℕ) : pr r a a = 1 := by simp [pr]

theorem pr_succ (r : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) : pr r a (b + 1) = pr r a b * r b := Finset.prod_Ico_succ_top h _

theorem pr_zero {D : ℕ} {r : ℕ → ℝ} (h : ∀ k, k < D → r k = 0) {a b : ℕ} (l : a < b) (hb : b ≤ D) : pr r a b = 0 :=
  Finset.prod_eq_zero (Finset.left_mem_Ico.2 l) (h a (by omega))

theorem pr_e {D : ℕ} {e r : ℕ → ℝ} (ep : ∀ r, r ≤ D → 0 < e r) (hr : ∀ k, k < D → r k = e (k + 1) / e k) {a : ℕ} : ∀ b, a ≤ b → b ≤ D → pr r a b = e b / e a := by
  intro b
  induction b with
  | zero => intro h _; obtain rfl : a = 0 := by omega
            rw [pr_same, div_self (ep _ (by omega)).ne']
  | succ b ih =>
    intro h hb
    rcases Nat.lt_or_ge b a with q | q
    · obtain rfl : a = b + 1 := by omega
      rw [pr_same, div_self (ep _ hb).ne']
    · rw [pr_succ r q, ih q (by omega), hr b (by omega)]
      have := (ep b (by omega)).ne'; have := (ep a (by omega)).ne'
      field_simp

section one

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}

/-- the point Σ e_(j-1) b_j v_j, with e_(-1) = 1 -/
noncomputable def zz (x : V → EV (D + 2)) (e : ℕ → ℝ) (w : Fin (D + 1) → V) (b : Fin (D + 1) → ℝ) : EV (D + 2) := ∑ j, (e j.1 * b j) • x (w j)

theorem zz_dot (r : EV (D + 2)) (e : ℕ → ℝ) (w : Fin (D + 1) → V) (b : Fin (D + 1) → ℝ) : r ⬝ᵥ zz x e w b = ∑ j, e j.1 * (b j * (r ⬝ᵥ x (w j))) := by
  unfold zz; rw [sdt]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- the equation W_(τ_i)(x) = 0 divided by e_i; τ_i is φ (i + 1) -/
noncomputable def Gq (T : Φ → V → Prop) (Mk : Set Φ) (l : Φ → EV (D + 2)) (x : V → EV (D + 2)) (e : ℕ → ℝ) (φ : ℕ → Set V) (w : Fin (D + 1) → V) (b : Fin (D + 1) → ℝ) (i : ℕ) : ℝ :=
  (∑ j : Fin (D + 1), if i < j.1 then e j.1 / e (i + 1) * (b j * (al T l (φ (i + 1)) ⬝ᵥ x (w j))) else 0) - ∑ j : Fin (D + 1), e j.1 * (b j * (al T l (φ (i + 1) ∩ mA T Mk) ⬝ᵥ x (w j)))

/-- the same equation in the ratios r_k -/
noncomputable def Gr (T : Φ → V → Prop) (Mk : Set Φ) (l : Φ → EV (D + 2)) (x : V → EV (D + 2)) (r : ℕ → ℝ) (φ : ℕ → Set V) (w : Fin (D + 1) → V) (b : Fin (D + 1) → ℝ) (i : ℕ) : ℝ :=
  (∑ j : Fin (D + 1), if i < j.1 then pr r (i + 1) j.1 * (b j * (al T l (φ (i + 1)) ⬝ᵥ x (w j))) else 0) - ∑ j : Fin (D + 1), pr r 0 j.1 * (b j * (al T l (φ (i + 1) ∩ mA T Mk) ⬝ᵥ x (w j)))

theorem Gq_Gr {e r : ℕ → ℝ} (e0 : e 0 = 1) (ep : ∀ r, r ≤ D → 0 < e r) (hr : ∀ k, k < D → r k = e (k + 1) / e k) (φ : ℕ → Set V) (w : Fin (D + 1) → V) (b : Fin (D + 1) → ℝ) (i : ℕ) : Gr T Mk l x r φ w b i = Gq T Mk l x e φ w b i := by
  unfold Gq Gr
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by
      split_ifs with h
      · rw [pr_e ep hr j.1 (by omega) (by omega)]
      · rfl
  · exact Finset.sum_congr rfl fun j _ => by rw [pr_e ep hr j.1 (by omega) (by omega), e0, div_one]

theorem zz_smul (e : ℕ → ℝ) (a : ℝ) (w : Fin (D + 1) → V) (b : Fin (D + 1) → ℝ) : zz x e w (a • b) = a • zz x e w b := by
  unfold zz; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, Pi.smul_apply, smul_eq_mul]; ring_nf

theorem Gq_smul (e : ℕ → ℝ) (a : ℝ) (φ : ℕ → Set V) (w : Fin (D + 1) → V) (b : Fin (D + 1) → ℝ) (i : ℕ) : Gq T Mk l x e φ w (a • b) i = a * Gq T Mk l x e φ w b i := by
  unfold Gq; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by
      split_ifs
      · simp only [Pi.smul_apply, smul_eq_mul]; ring
      · ring
  · exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- the scaled equation at ratios 0 -/
theorem Gr_zero {r : ℕ → ℝ} (hr : ∀ k, k < D → r k = 0) (φ : ℕ → Set V) (w : Fin (D + 1) → V) (b : Fin (D + 1) → ℝ) {i : ℕ} (hi : i < D) :
    Gr T Mk l x r φ w b i = b ⟨i + 1, by omega⟩ * (al T l (φ (i + 1)) ⬝ᵥ x (w ⟨i + 1, by omega⟩)) - b 0 * (al T l (φ (i + 1) ∩ mA T Mk) ⬝ᵥ x (w 0)) := by
  unfold Gr
  congr 1
  · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (D + 1)) (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
    · simp [pr_same]
    · split_ifs with h
      · have : j.1 ≠ i + 1 := fun q => hj (Fin.ext q)
        rw [pr_zero hr (by omega) (by omega), zero_mul]
      · rfl
  · rw [Finset.sum_eq_single (0 : Fin (D + 1)) (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
    · simp [pr_same]
    · have : j.1 ≠ 0 := fun q => hj (Fin.ext q)
      rw [pr_zero hr (by omega) (by omega), zero_mul]

variable (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v)

/-- the vertices v_j of a flag: v_j is in τ_j and not in τ_(j-1) -/
def Vs (φ : Flg T Mk D) (w : Fin (D + 1) → V) : Prop := ∀ j : Fin (D + 1), w j ∈ φ.1 (j.1 + 1) ∧ w j ∉ φ.1 j.1

theorem vs_ex (φ : Flg T Mk D) : ∃ w, Vs φ w := by
  have : ∀ j : Fin (D + 1), ∃ v, v ∈ φ.1 (j.1 + 1) ∧ v ∉ φ.1 j.1 := fun j => Set.exists_of_ssubset (φ.2.2.1 j.1 (by omega)).2
  choose w hw using this; exact ⟨w, hw⟩

include P tb

theorem unm (φ : Flg T Mk D) {a : V} (h : a ∈ φ.1 1) : a ∉ mA T Mk := fun ⟨f, hf, k⟩ => by
  have F := flg_fl P tb φ
  refine φ.2.2.2.2 ⟨f, hf, ?_⟩
  rw [← r1_eq P tb (F.vf 1) (F.rk_eq (ru P) (by omega)) h]
  rintro v rfl; exact k

theorem fnu (φ : Flg T Mk D) {i : ℕ} (h : i < D + 2) : φ.1 i ≠ Set.univ := fun q => by have := (φ.2.2.1 i h).2; rw [q] at this; exact this.2 (Set.subset_univ _)

/-- AT RATIOS 0: b_(i+1) α_(τ_i)(v_(i+1)) = b_0 α_((τ_i)_𝒜)(v_0), so all b_j are positive -/
theorem lead (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (φ : Flg T Mk D) {w : Fin (D + 1) → V} (hw : Vs φ w) {b : Fin (D + 1) → ℝ} (b0 : b ≠ 0) (bn : 0 ≤ b 0)
    {r : ℕ → ℝ} (hr : ∀ k, k < D → r k = 0) (h : ∀ i, i < D → Gr T Mk l x r φ.1 w b i = 0) : ∀ j, 0 < b j := by
  have a1 : ∀ i (hi : i < D), 0 < al T l (φ.1 (i + 1)) ⬝ᵥ x (w ⟨i + 1, by omega⟩) := fun i hi => al_pos P tb (φ.2.2.1 (i + 1) (by omega)).1 (hw ⟨i + 1, by omega⟩).2
  have a2 : ∀ i (hi : i < D), 0 < al T l (φ.1 (i + 1) ∩ mA T Mk) ⬝ᵥ x (w 0) := fun i hi => by
    have f := (φ.2.2.1 (i + 1) (by omega)).1
    refine al_pos P tb (inA_face f (one _ f (fnu P tb φ (by omega))) ((fa_vf P tb _).2 (v0 P))) fun q => unm P tb φ ?_ q.2
    exact (hw 0).1
  have a3 : ∀ i (hi : i < D), b ⟨i + 1, by omega⟩ * (al T l (φ.1 (i + 1)) ⬝ᵥ x (w ⟨i + 1, by omega⟩)) = b 0 * (al T l (φ.1 (i + 1) ∩ mA T Mk) ⬝ᵥ x (w 0)) := fun i hi => by
    have := h i hi; rw [Gr_zero hr _ _ _ hi] at this; linarith
  have b1 : 0 < b 0 := lt_of_le_of_ne bn fun q => b0 (funext fun j => by
    by_cases j0 : j = 0
    · rw [j0]; exact q.symm
    · obtain ⟨i, hi⟩ : ∃ i, j.1 = i + 1 := Nat.exists_eq_succ_of_ne_zero fun q => j0 (Fin.ext q)
      have := a3 i (by omega)
      rw [← q, zero_mul] at this
      have k := (mul_eq_zero.1 this).resolve_right (a1 i (by omega)).ne'
      rw [show j = ⟨i + 1, by omega⟩ from Fin.ext hi]; exact k)
  intro j
  by_cases j0 : j = 0
  · rw [j0]; exact b1
  · obtain ⟨i, hi⟩ : ∃ i, j.1 = i + 1 := Nat.exists_eq_succ_of_ne_zero fun q => j0 (Fin.ext q)
    rw [show j = ⟨i + 1, by omega⟩ from Fin.ext hi]
    exact pos_of_mul_pos_left (by rw [a3 i (by omega)]; exact mul_pos b1 (a2 i (by omega))) (a1 i (by omega)).le

/-- the equation of τ_i in the coordinates b -/
theorem Gq_eq (φ : Flg T Mk D) {w : Fin (D + 1) → V} (hw : Vs φ w) {e : ℕ → ℝ} (b : Fin (D + 1) → ℝ) {i : ℕ} (h0 : e (i + 1) ≠ 0) :
    al T l (φ.1 (i + 1)) ⬝ᵥ zz x e w b - e (i + 1) * (al T l (φ.1 (i + 1) ∩ mA T Mk) ⬝ᵥ zz x e w b) = e (i + 1) * Gq T Mk l x e φ.1 w b i := by
  unfold Gq; rw [mul_sub, zz_dot, zz_dot]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · field_simp
  · rw [al_in tb (fl_mono (flg_fl P tb φ) (show j.1 + 1 ≤ i + 1 by omega) (hw j).1)]; ring

/-- v_0, ..., v_(k-1) span the face k of the flag -/
theorem spn (φ : Flg T Mk D) {w : Fin (D + 1) → V} (hw : Vs φ w) : ∀ k, k ≤ D + 1 → ∀ z ∈ Submodule.span ℝ (x '' φ.1 k), ∃ c : Fin (D + 1) → ℝ, (∀ j, k ≤ j.1 → c j = 0) ∧ z = ∑ j, c j • x (w j) := by
  intro k
  induction k with
  | zero =>
    intro _ z hz
    rw [φ.2.1, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hz
    exact ⟨0, fun _ _ => rfl, by simp [hz]⟩
  | succ k ih =>
    intro hk z hz
    obtain ⟨s, u, hu, e⟩ := stp P tb (flg_fl P tb φ) (show k < D + 2 by omega) hz (hw ⟨k, by omega⟩).1 (hw ⟨k, by omega⟩).2
    obtain ⟨c, c0, hc⟩ := ih (by omega) u hu
    refine ⟨fun j => (if j = ⟨k, by omega⟩ then s else 0) + c j, fun j hj => ?_, ?_⟩
    · show (if j = ⟨k, by omega⟩ then s else 0) + c j = 0
      rw [ite_eq_right (fun q => by rw [q] at hj; simp at hj), c0 j (by omega), add_zero]
    · simp only [add_smul]
      rw [Finset.sum_add_distrib, ← hc, e, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (D + 1)) (fun j _ hj => by rw [ite_eq_right hj, zero_smul]) (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]

/-- a solution of the equations of the flag is Σ e_(j-1) b_j v_j with the scaled equations -/
theorem rep (φ : Flg T Mk D) {w : Fin (D + 1) → V} (hw : Vs φ w) {e : ℕ → ℝ} (et : e (D + 1) = 0) (ep : ∀ r, r ≤ D → 0 < e r) {z : EV (D + 2)} (h : ∀ i, 1 ≤ i → i ≤ D + 1 → al T l (φ.1 i) ⬝ᵥ z = e i * (al T l (φ.1 i ∩ mA T Mk) ⬝ᵥ z)) :
    ∃ b, z = zz x e w b ∧ ∀ i, i < D → Gq T Mk l x e φ.1 w b i = 0 := by
  have h1 := h (D + 1) (by omega) le_rfl
  rw [et, zero_mul] at h1
  have h2 := low P tb (flg_fl P tb φ) (z := z) 1 (D + 1) (by omega) fun i a b => by rw [show i = D + 1 by omega]; exact h1
  obtain ⟨c, -, hc⟩ := spn P tb φ hw (D + 1) le_rfl z h2
  have ee : z = zz x e w fun j => (e j.1)⁻¹ * c j := by
    rw [hc]; unfold zz
    exact Finset.sum_congr rfl fun j _ => by rw [mul_inv_cancel_left₀ (ep _ (by omega)).ne']
  refine ⟨_, ee, fun i hi => ?_⟩
  have := h (i + 1) (by omega) (by omega)
  rw [← sub_eq_zero, ee, Gq_eq P tb φ hw _ (ep _ (by omega)).ne'] at this
  exact (mul_eq_zero.1 this).resolve_left (ep _ (by omega)).ne'

end one

/-! ## 3. What small ratios give, and that it is given locally uniformly -/
/-- the properties of a list e whose ratios are at most a small t -/
structure Sm {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} (x : V → EV (D + 2)) (l : Φ → EV (D + 2)) (T : Φ → V → Prop) (Mk : Set Φ) (w : Flg T Mk D → Fin (D + 1) → V) (C t : ℝ) (e : ℕ → ℝ) : Prop where
  hv : ∀ φ, Vs φ (w φ)
  p : 0 < t
  o : t < 1
  /-- the list e: e_(-1) = 1, e_D = 0, and each number is at most t times the one before it -/
  e0 : e 0 = 1
  et : e (D + 1) = 0
  ep : ∀ r, r ≤ D → 0 < e r
  es : ∀ r, r ≤ D → e (r + 1) ≤ t * e r
  /-- comparison at vertices -/
  c : ∀ σ τ, Fa T σ → Fa T τ → ∀ v, al T l (σ ∩ τ) ⬝ᵥ x v ≤ C * (al T l σ ⬝ᵥ x v + al T l τ ⬝ᵥ x v)
  h : 2 * C * t < 1
  /-- the vertices of X -/
  a : ∀ ρ v, Fa T ρ → v ∉ ρ → t * (al T l (ρ ∩ mA T Mk) ⬝ᵥ x v) < al T l ρ ⬝ᵥ x v
  /-- the solutions for a flag: positive b_j, and the leading terms dominate -/
  f : ∀ φ b, b ≠ 0 → 0 ≤ b 0 → (∀ i, i < D → Gq T Mk l x e φ.1 (w φ) b i = 0) → (∀ j, 0 < b j) ∧ ∀ ρ j, Fa T ρ → w φ j ∉ ρ → t * (al T l (ρ ∩ mA T Mk) ⬝ᵥ zz x e (w φ) b) < b j * (al T l ρ ⬝ᵥ x (w φ j))

/-- a later number is at most t times an earlier one -/
theorem Sm.dn {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ} {w : Flg T Mk D → Fin (D + 1) → V} {C t : ℝ} {e : ℕ → ℝ} (S : Sm x l T Mk w C t e) {j : ℕ} : ∀ k, j < k → k ≤ D + 1 → e k ≤ e j * t := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h hk
    have s := S.es k (by omega)
    rcases Nat.lt_or_ge j k with q | q
    · have a := ih q (by omega)
      have p := S.ep j (by omega)
      have := mul_le_mul_of_nonneg_left a S.p.le
      have := mul_le_mul_of_nonneg_left S.o.le (mul_pos p S.p).le
      nlinarith
    · obtain rfl : j = k := by omega
      rw [mul_comm] at s; exact s

/-- the ratios among the bounded variables -/
noncomputable def rr {D : ℕ} (q : Fin (D + 1) ⊕ Fin D → ℝ) : ℕ → ℝ := fun k => if h : k < D then q (.inr ⟨k, h⟩) else 0

section fam

variable {σ : Type} [Fintype σ] {E H : Finset (MvPolynomial σ ℚ)} {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : Basic E H → V → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}

theorem NF.pr (a : ℕ) : ∀ b, NF fun (_ : Basic E H) (_ : ℝ) (q : Fin (D + 1) ⊕ Fin D → ℝ) => pr (rr q) a b := by
  have one : NF fun (_ : Basic E H) (_ : ℝ) (_ : Fin (D + 1) ⊕ Fin D → ℝ) => (1 : ℝ) := by simpa using NF.rat (E0 := E) (H0 := H) (ι := Fin (D + 1) ⊕ Fin D) 1
  intro b
  induction b with
  | zero => simpa [Tr.pr] using one
  | succ b ih =>
    by_cases h : a ≤ b
    · simp only [pr_succ _ h]
      refine ih.mul ?_
      by_cases k : b < D
      · simp only [rr, k, dite_true]; exact NF.var _
      · simp only [rr, k, dite_false]; exact NF.zero
    · have : ∀ r, Tr.pr r a (b + 1) = 1 := fun r => by rw [Tr.pr, Finset.Ico_eq_empty (by omega), Finset.prod_empty]
      simp only [this]; exact one

theorem sm_below (cl : IsClosed (Basic E H)) (pol : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ T f v) (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a)
    (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (w : Flg T Mk D → Fin (D + 1) → V) (hw : ∀ φ, Vs φ (w φ)) :
    ∃ C : Basic E H → ℝ, Below fun y t => 0 < t → ∀ e : ℕ → ℝ, e 0 = 1 → e (D + 1) = 0 → (∀ r, r ≤ D → 0 < e r) → (∀ r, r ≤ D → e (r + 1) ≤ t * e r) → Sm (x y) (l y) T Mk w (C y) t e := by
  classical
  have ar : ∀ τ v, Reg E H fun y => al T (l y) τ ⬝ᵥ x y v := fun τ v => Reg.dot (al_reg lr τ) (xr v)
  obtain ⟨C, Cr, hC⟩ := bdd (E := E) (H := H) (I := Set V × V) (fun i y => al T (l y) i.1 ⬝ᵥ x y i.2) fun i => ar i.1 i.2
  have C1 : ∀ y, 1 ≤ C y := fun y => (hC y).1
  let Q := Fin (D + 1) ⊕ Fin D
  let bq : (Q → ℝ) → Fin (D + 1) → ℝ := fun q j => q (.inl j)
  have nn : NF fun (_ : Basic E H) (_ : ℝ) (q : Q → ℝ) => bq q ⬝ᵥ bq q := by simp only [dotProduct]; exact NF.sum _ fun i => (NF.var _).mul (NF.var _)
  have n1 : NF fun (_ : Basic E H) (_ : ℝ) (_ : Q → ℝ) => (1 : ℝ) := by simpa using NF.rat (E0 := E) (H0 := H) (ι := Q) 1
  have nt : ∀ (φ : Flg T Mk D) τ (j : Fin (D + 1)), NF fun (y : Basic E H) (_ : ℝ) (q : Q → ℝ) => bq q j * (al T (l y) τ ⬝ᵥ x y (w φ j)) := fun φ τ j => (NF.var _).mul (NF.reg (ar _ _))
  have nz : ∀ (φ : Flg T Mk D) τ, NF fun (y : Basic E H) (_ : ℝ) (q : Q → ℝ) => ∑ j : Fin (D + 1), pr (rr q) 0 j.1 * (bq q j * (al T (l y) τ ⬝ᵥ x y (w φ j))) := fun φ τ => NF.sum _ fun j => (NF.pr _ _).mul (nt φ τ j)
  have ng : ∀ (φ : Flg T Mk D) i, NF fun (y : Basic E H) (_ : ℝ) (q : Q → ℝ) => Gr T Mk (l y) (x y) (rr q) φ.1 (w φ) (bq q) i := fun φ i => by
    unfold Gr
    have m1 : NF fun (_ : Basic E H) (_ : ℝ) (_ : Q → ℝ) => (-1 : ℝ) := by simpa using NF.rat (E0 := E) (H0 := H) (ι := Q) (-1)
    have a : NF fun (y : Basic E H) (_ : ℝ) (q : Q → ℝ) => ∑ j : Fin (D + 1), if i < j.1 then pr (rr q) (i + 1) j.1 * (bq q j * (al T (l y) (φ.1 (i + 1)) ⬝ᵥ x y (w φ j))) else 0 := NF.sum _ fun j => by
      by_cases h : i < j.1 <;> simp only [h, ite_true, ite_false]
      · exact (NF.pr _ _).mul (nt φ _ j)
      · exact NF.zero
    have := a.add (m1.mul (nz φ (φ.1 (i + 1) ∩ mA T Mk)))
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  -- the flags
  let A1 : Flg T Mk D × (Fin (D + 1) ⊕ Set V × Fin (D + 1)) → Basic E H → ℝ → (Q → ℝ) → Prop := fun k y e q => (1 ≤ bq q ⬝ᵥ bq q ∧ bq q ⬝ᵥ bq q ≤ 1) ∧ 0 ≤ q (.inl 0) ∧ (∀ i : Fin D, 0 ≤ q (.inr i) ∧ q (.inr i) ≤ e ∧ q (.inr i) ≤ 1) ∧
    (∀ i : Fin D, Gr T Mk (l y) (x y) (rr q) k.1.1 (w k.1) (bq q) i.1 ≤ 0 ∧ 0 ≤ Gr T Mk (l y) (x y) (rr q) k.1.1 (w k.1) (bq q) i.1) ∧
    match k.2 with
    | .inl j => q (.inl j) ≤ 0
    | .inr (ρ, j) => (Fa T ρ ∧ w k.1 j ∉ ρ) ∧ bq q j * (al T (l y) ρ ⬝ᵥ x y (w k.1 j)) ≤ e * ∑ j' : Fin (D + 1), pr (rr q) 0 j'.1 * (bq q j' * (al T (l y) (ρ ∩ mA T Mk) ⬝ᵥ x y (w k.1 j')))
  have B1 := below_of cl (V := A1) (R := 1) (fun ⟨φ, k⟩ => by
      refine ((VS.le n1 nn).and (VS.le nn n1)).and ((VS.le NF.zero (NF.var _)).and ((VS.fin fun i : Fin D => (VS.le NF.zero (NF.var _)).and ((VS.le (NF.var _) NF.eps).and (VS.le (NF.var _) n1))).and ((VS.fin fun i : Fin D => (VS.le (ng φ i.1) NF.zero).and (VS.le NF.zero (ng φ i.1))).and ?_)))
      rcases k with j | ⟨ρ, j⟩
      · exact VS.le (NF.var _) NF.zero
      · exact (VS.triv _).and (VS.le (nt φ ρ j) (NF.eps.mul (nz φ _)))) (fun k y e q h i => by
      rcases i with i | i
      · exact coord1 (z := bq q) h.1.2 i
      · obtain ⟨a, -, b⟩ := h.2.2.1 i
        rw [abs_of_nonneg a]; exact b) (by
      rintro ⟨φ, k⟩ y q ⟨⟨a1, -⟩, a2, ar, a3, a4⟩
      have r0 : ∀ k, k < D → rr q k = 0 := fun k hk => by
        obtain ⟨a, b, -⟩ := ar ⟨k, hk⟩
        simp only [rr, hk, dite_true]; exact le_antisymm b a
      have b0 : bq q ≠ 0 := fun k => by rw [k, dotProduct_zero] at a1; linarith
      have pos := lead (pol y) (tab y) one φ (hw φ) b0 a2 r0 fun i hi => le_antisymm (a3 ⟨i, hi⟩).1 (a3 ⟨i, hi⟩).2
      rcases k with j | ⟨ρ, j⟩
      · exact absurd (pos j) (not_lt.2 a4)
      · obtain ⟨⟨f, n⟩, a5⟩ := a4
        rw [zero_mul] at a5
        exact absurd (mul_pos (pos j) (al_pos (pol y) (tab y) f n)) (not_lt.2 a5))
  -- the vertices, C and 1
  let A2 : Option (Option (Set V × V)) → Basic E H → ℝ → (Q → ℝ) → Prop := fun k y e q => (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
    match k with
    | none => 1 ≤ e
    | some none => 1 ≤ 2 * (C y * C y) * e
    | some (some (ρ, v)) => (Fa T ρ ∧ v ∉ ρ) ∧ al T (l y) ρ ⬝ᵥ x y v ≤ e * (al T (l y) (ρ ∩ mA T Mk) ⬝ᵥ x y v)
  have B2 := below_of cl (V := A2) (R := 1) (fun k => by
      refine (VS.fin fun i => (VS.le NF.zero (NF.var _)).and (VS.le (NF.var _) n1)).and ?_
      rcases k with _ | _ | ⟨ρ, v⟩
      · exact VS.le n1 NF.eps
      · have n2 : NF fun (_ : Basic E H) (_ : ℝ) (_ : Q → ℝ) => (2 : ℝ) := by simpa using NF.rat (E0 := E) (H0 := H) (ι := Q) 2
        exact VS.le n1 ((n2.mul ((NF.reg Cr).mul (NF.reg Cr))).mul NF.eps)
      · exact (VS.triv _).and (VS.le (NF.reg (ar _ _)) (NF.eps.mul (NF.reg (ar _ _))))) (fun k y e q h i => by
      obtain ⟨a, b⟩ := h.1 i
      rw [abs_of_nonneg a]; exact b) (by
      rintro (_ | _ | ⟨ρ, v⟩) y q ⟨-, a4⟩
      · have a4 : (1 : ℝ) ≤ 0 := a4
        linarith
      · have a4 : (1 : ℝ) ≤ 2 * (C y * C y) * 0 := a4
        rw [mul_zero] at a4; linarith
      · obtain ⟨⟨f, n⟩, a5⟩ := a4
        rw [zero_mul] at a5
        exact absurd (al_pos (pol y) (tab y) f n) (not_lt.2 a5))
  obtain ⟨C', N', C0, N0, h⟩ := B1.and B2
  refine ⟨fun y => C y * C y, C', N', C0, N0, fun y t t0 t1 _ e e0 et ep es => ?_⟩
  obtain ⟨h1, h2⟩ := h y t t0 t1
  have z0 : ∀ i : Q, 0 ≤ (0 : Q → ℝ) i ∧ (0 : Q → ℝ) i ≤ 1 := fun i => ⟨le_rfl, zero_le_one⟩
  have t1' : t < 1 := not_le.1 fun q => h2 none 0 ⟨z0, q⟩
  refine ⟨hw, t0, t1', e0, et, ep, es, fun σ τ fσ fτ v => ?_, not_le.1 fun q => h2 (some none) 0 ⟨z0, q⟩, fun ρ v f n => not_le.1 fun q => h2 (some (some (ρ, v))) 0 ⟨z0, ⟨f, n⟩, q⟩, fun φ b b0 bn hb => ?_⟩
  · have c1 := C1 y
    have cc : 0 ≤ C y * C y := mul_self_nonneg _
    have n1 := al_nn (T := T) (fun f => (pol y).nn f v) σ
    have n2 := al_nn (T := T) (fun f => (pol y).nn f v) τ
    have up := (le_abs_self _).trans ((hC y).2 (σ ∩ τ, v)).1
    have low : ∀ ρ, Fa T ρ → v ∉ ρ → C y ≤ C y * C y * (al T (l y) ρ ⬝ᵥ x y v) := fun ρ f n => by
      have := ((hC y).2 (ρ, v)).2 fun y' => al_pos (pol y') (tab y') f n
      rw [mul_assoc]; exact le_mul_of_one_le_right (by linarith) this
    show _ ≤ C y * C y * _
    rw [mul_add]
    by_cases v1 : v ∈ σ
    · by_cases v2 : v ∈ τ
      · rw [al_in (tab y) (τ := σ ∩ τ) ⟨v1, v2⟩]; exact add_nonneg (mul_nonneg cc n1) (mul_nonneg cc n2)
      · exact (up.trans (low τ fτ v2)).trans (le_add_of_nonneg_left (mul_nonneg cc n1))
    · exact (up.trans (low σ fσ v1)).trans (le_add_of_nonneg_right (mul_nonneg cc n2))
  · obtain ⟨a, a0, ha⟩ := unit1 b0
    -- the point of the bounded variables: a multiple of b, and the ratios of e
    let q : Q → ℝ := Sum.elim (a • b) fun k => e (k.1 + 1) / e k.1
    have hr : ∀ k, k < D → rr q k = e (k + 1) / e k := fun k hk => by simp only [rr, hk, dite_true]; rfl
    have base : (1 ≤ bq q ⬝ᵥ bq q ∧ bq q ⬝ᵥ bq q ≤ 1) ∧ 0 ≤ q (.inl 0) ∧ (∀ i : Fin D, 0 ≤ q (.inr i) ∧ q (.inr i) ≤ t ∧ q (.inr i) ≤ 1) ∧ ∀ i : Fin D, Gr T Mk (l y) (x y) (rr q) φ.1 (w φ) (bq q) i.1 ≤ 0 ∧ 0 ≤ Gr T Mk (l y) (x y) (rr q) φ.1 (w φ) (bq q) i.1 := by
      refine ⟨⟨ha.ge, ha.le⟩, mul_nonneg a0.le bn, fun i => ?_, fun i => by
        rw [Gq_Gr e0 ep hr]; show Gq T Mk (l y) (x y) e φ.1 (w φ) (a • b) i.1 ≤ 0 ∧ 0 ≤ Gq T Mk (l y) (x y) e φ.1 (w φ) (a • b) i.1
        rw [Gq_smul, hb _ i.2, mul_zero]; exact ⟨le_rfl, le_rfl⟩⟩
      have p1 := ep i.1 (by omega)
      have le : e (i.1 + 1) / e i.1 ≤ t := (div_le_iff₀ p1).2 (es i.1 (by omega))
      exact ⟨(div_pos (ep _ (by omega)) p1).le, le, le.trans t1'.le⟩
    have pz : ∀ τ, ∑ j : Fin (D + 1), pr (rr q) 0 j.1 * (bq q j * (al T (l y) τ ⬝ᵥ x y (w φ j))) = a * (al T (l y) τ ⬝ᵥ zz (x y) e (w φ) b) := fun τ => by
      rw [← smul_eq_mul, ← dotProduct_smul, ← zz_smul, zz_dot]
      exact Finset.sum_congr rfl fun j _ => by rw [pr_e ep hr j.1 (by omega) (by omega), e0, div_one]; rfl
    refine ⟨fun j => ?_, fun ρ j f n => ?_⟩
    · by_contra q'
      exact h1 (φ, .inl j) q ⟨base.1, base.2.1, base.2.2.1, base.2.2.2, mul_nonpos_of_nonneg_of_nonpos a0.le (not_lt.1 q')⟩
    · by_contra q'
      refine h1 (φ, .inr (ρ, j)) q ⟨base.1, base.2.1, base.2.2.1, base.2.2.2, ⟨f, n⟩, ?_⟩
      have := mul_le_mul_of_nonneg_left (not_lt.1 q') a0.le
      show (a * b j) * _ ≤ t * _
      rw [pz]
      linarith

end fam

/-! ## 4. The vertex of a flag, the marked vertices and the chain -/
section signs

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ} {w : Flg T Mk D → Fin (D + 1) → V} {C t : ℝ} {e : ℕ → ℝ}

theorem r1_iff {e : ℕ → ℝ} {φ : ℕ → Set V} {z : EV (D + 2)} (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ D + 1) : (R1 T Mk l e φ *ᵥ z) ⟨i, by omega⟩ = al T l (φ i) ⬝ᵥ z - e i * (al T l (φ i ∩ mA T Mk) ⬝ᵥ z) := by
  show (al T l (φ i) - (if i = 0 then 0 else e i) • al T l (φ i ∩ mA T Mk)) ⬝ᵥ z = _
  rw [ite_eq_right (by omega), sub_dotProduct, smul_dotProduct, smul_eq_mul]

theorem r1_0 {e : ℕ → ℝ} {φ : ℕ → Set V} {z : EV (D + 2)} : (R1 T Mk l e φ *ᵥ z) 0 = al T l (φ 0) ⬝ᵥ z := by
  show (al T l (φ 0) - (if (0 : ℕ) = 0 then 0 else e 0) • al T l (φ 0 ∩ mA T Mk)) ⬝ᵥ z = _
  rw [ite_eq_left rfl, zero_smul, sub_zero]

variable (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (Sg : Sm x l T Mk w C t e)

include P tb Sg

/-- the sign of α_∅ at a solution with b_0 ≥ 0 -/
theorem top_pos (φ : Flg T Mk D) {b : Fin (D + 1) → ℝ} (b0 : b ≠ 0) (bn : 0 ≤ b 0) (hb : ∀ i, i < D → Gq T Mk l x e φ.1 (w φ) b i = 0) {ρ : Set V} {j : Fin (D + 1)} (hρ : Fa T ρ) (hj : w φ j ∉ ρ) : 0 < al T l ρ ⬝ᵥ zz x e (w φ) b := by
  rw [zz_dot]
  have q := (Sg.f φ b b0 bn hb).1
  exact Finset.sum_pos' (fun i _ => mul_nonneg (Sg.ep _ (by omega)).le (mul_nonneg (q i).le (al_nn (fun f => P.nn f _) _))) ⟨j, Finset.mem_univ _, mul_pos (Sg.ep _ (by omega)) (mul_pos (q j) (al_pos P tb hρ hj))⟩

theorem r1_inj (φ : Flg T Mk D) {z : EV (D + 2)} (h0 : al T l (φ.1 0) ⬝ᵥ z = 0) (h : ∀ i, 1 ≤ i → i ≤ D + 1 → al T l (φ.1 i) ⬝ᵥ z = e i * (al T l (φ.1 i ∩ mA T Mk) ⬝ᵥ z)) : z = 0 := by
  obtain ⟨b, rfl, hb⟩ := rep P tb φ (Sg.hv φ) Sg.et Sg.ep h
  rw [φ.2.1] at h0
  have fe : Fa T ∅ := (fa_vf P tb _).2 (v0 P)
  by_cases b0 : b = 0
  · rw [b0]; unfold zz; simp
  rcases le_total 0 (b 0) with s | s
  · exact absurd h0 (top_pos P tb Sg φ b0 s hb fe (j := 0) (Set.notMem_empty _)).ne'
  · have := top_pos P tb Sg φ (b := (-1 : ℝ) • b) (smul_ne_zero (by norm_num) b0) (by show 0 ≤ (-1 : ℝ) * b 0; linarith) (fun i hi => by rw [Gq_smul, hb i hi, mul_zero]) fe (j := 0) (Set.notMem_empty _)
    rw [zz_smul, dotProduct_smul, h0, smul_zero] at this
    exact absurd this (lt_irrefl _)

/-- the system stays invertible -/
theorem det1 (φ : Flg T Mk D) : (R1 T Mk l e φ.1).det ≠ 0 := fun q => by
  obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.2 q
  refine z0 (r1_inj P tb Sg φ ?_ fun i h1 h2 => ?_)
  · rw [← r1_0, hz]; rfl
  · rw [← sub_eq_zero, ← r1_iff i h1 h2, hz]; rfl

theorem uu_eq (φ : Flg T Mk D) : al T l (φ.1 0) ⬝ᵥ uu T Mk l e φ.1 = 1 ∧ ∀ i, 1 ≤ i → i ≤ D + 1 → al T l (φ.1 i) ⬝ᵥ uu T Mk l e φ.1 = e i * (al T l (φ.1 i ∩ mA T Mk) ⬝ᵥ uu T Mk l e φ.1) := by
  have : R1 T Mk l e φ.1 *ᵥ uu T Mk l e φ.1 = Pi.single 0 1 := by unfold uu; rw [mulVec_mulVec, mul_iv (det1 P tb Sg φ), one_mulVec]
  refine ⟨by rw [← r1_0, this, Pi.single_eq_same], fun i h1 h2 => ?_⟩
  rw [← sub_eq_zero, ← r1_iff i h1 h2, this, Pi.single_eq_of_ne]
  exact fun q => by have := congrArg Fin.val q; simp at this; omega

/-- each face outside the flag, of rank r, misses some v_j with j < r -/
theorem miss (φ : Flg T Mk D) {ρ : Set V} (hρ : Fa T ρ) (nu : ρ ≠ Set.univ) (no : φ.1 (rk x ρ) ≠ ρ) : ∃ j : Fin (D + 1), j.1 < rk x ρ ∧ w φ j ∉ ρ := by
  have vρ := (fa_vf P tb _).1 hρ
  have r2 := face_rk_lt vρ (lt_of_le_of_ne (Set.subset_univ _) nu)
  rw [ru P] at r2
  by_contra q
  push Not at q
  have F := flg_fl P tb φ
  have s : φ.1 (rk x ρ) ⊆ ρ := fun u hu => by
    obtain ⟨c, c0, hc⟩ := spn P tb φ (Sg.hv φ) (rk x ρ) (by omega) (x u) (Submodule.subset_span ⟨u, hu, rfl⟩)
    by_contra k
    refine (al_pos P tb hρ k).ne' ?_
    rw [hc, sdt]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : j.1 < rk x ρ
    · rw [al_in tb (q j h), mul_zero]
    · rw [c0 j (by omega), zero_mul]
  exact no (eq_of_rk (F.vf _) s (by rw [F.rk_eq (ru P) (by omega)]))

/-- THE SIGNS AT u_φ: the leading term of a face outside the flag dominates the subtraction -/
theorem uu_pos (φ : Flg T Mk D) {ρ : Set V} (hρ : Fa T ρ) (ne : ρ ≠ ∅) (nu : ρ ≠ Set.univ) (no : ∀ i, 1 ≤ i → i ≤ D + 1 → φ.1 i ≠ ρ) :
    0 < al T l ρ ⬝ᵥ uu T Mk l e φ.1 ∧ 0 < al T l ρ ⬝ᵥ uu T Mk l e φ.1 - e (rk x ρ) * (al T l (ρ ∩ mA T Mk) ⬝ᵥ uu T Mk l e φ.1) := by
  have vρ := (fa_vf P tb _).1 hρ
  have r1 := face_rk_lt (v0 P) (lt_of_le_of_ne (Set.empty_subset _) ne.symm)
  have r2 := face_rk_lt vρ (lt_of_le_of_ne (Set.subset_univ _) nu)
  rw [ru P] at r2
  obtain ⟨u0, u1⟩ := uu_eq P tb Sg φ
  obtain ⟨b, hz, hb⟩ := rep P tb φ (Sg.hv φ) Sg.et Sg.ep u1
  rw [φ.2.1] at u0
  have fe : Fa T ∅ := (fa_vf P tb _).2 (v0 P)
  rw [hz] at u0 ⊢
  have b0 : b ≠ 0 := fun q => by rw [q] at u0; unfold zz at u0; simp at u0
  have bn : 0 ≤ b 0 := by
    by_contra s
    have := top_pos P tb Sg φ (b := (-1 : ℝ) • b) (smul_ne_zero (by norm_num) b0) (by show 0 ≤ (-1 : ℝ) * b 0; linarith) (fun i hi => by rw [Gq_smul, hb i hi, mul_zero]) fe (j := 0) (Set.notMem_empty _)
    rw [zz_smul, dotProduct_smul, u0, smul_eq_mul] at this; linarith
  obtain ⟨j, j1, j2⟩ := miss P tb Sg φ hρ nu (no _ (by omega) (by omega))
  refine ⟨top_pos P tb Sg φ b0 bn hb hρ j2, ?_⟩
  obtain ⟨s1, s2⟩ := Sg.f φ b b0 bn hb
  have s3 := mul_lt_mul_of_pos_left (s2 ρ j hρ j2) (Sg.ep j.1 (by omega))
  have pz : ∀ τ, 0 ≤ al T l τ ⬝ᵥ zz x e (w φ) b := fun τ => by
    rw [zz_dot]; exact Finset.sum_nonneg fun i _ => mul_nonneg (Sg.ep _ (by omega)).le (mul_nonneg (s1 i).le (al_nn (fun f => P.nn f _) _))
  have s4 : e j.1 * (b j * (al T l ρ ⬝ᵥ x (w φ j))) ≤ al T l ρ ⬝ᵥ zz x e (w φ) b := by
    rw [zz_dot]
    exact Finset.single_le_sum (f := fun j : Fin (D + 1) => e j.1 * (b j * (al T l ρ ⬝ᵥ x (w φ j)))) (fun i _ => mul_nonneg (Sg.ep _ (by omega)).le (mul_nonneg (s1 i).le (al_nn (fun f => P.nn f _) _))) (Finset.mem_univ j)
  have s5 : e (rk x ρ) ≤ e j.1 * t := Sg.dn _ j1 (by omega)
  have s6 := mul_le_mul_of_nonneg_right s5 (pz (ρ ∩ mA T Mk))
  rw [mul_assoc] at s6
  linarith

/-- THE SIGNS AT THE MARKED VERTICES -/
theorem mk_sg {ρ : Set V} (hρ : Fa T ρ) (ne : ρ.Nonempty) (nu : ρ ≠ Set.univ) {a : V} (ha : a ∈ mA T Mk) : 0 ≤ (al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ x a ∧ ((al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ x a = 0 ↔ a ∈ ρ) := by
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  by_cases q : a ∈ ρ
  · rw [al_in tb q, al_in tb (τ := ρ ∩ mA T Mk) ⟨q, ha⟩]; simp [q]
  · have r1 := face_rk_lt (v0 P) (lt_of_le_of_ne (Set.empty_subset _) ne.ne_empty.symm)
    have s1 : e (rk x ρ) ≤ t := by have := Sg.dn (j := 0) (rk x ρ) (by rw [rk_empty] at r1; exact r1) (by have := face_rk_lt ((fa_vf P tb _).1 hρ) (lt_of_le_of_ne (Set.subset_univ _) nu); rw [ru P] at this; omega); rwa [Sg.e0, one_mul] at this
    have s2 := mul_le_mul_of_nonneg_right s1 (al_nn (T := T) (fun f => P.nn f a) (ρ ∩ mA T Mk))
    have s3 := Sg.a ρ a hρ q
    exact ⟨by linarith, iff_of_false (by linarith) q⟩

/-- THE TIGHT FORMS BELONG TO A CHAIN -/
theorem chn1 (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) {z : EV (D + 2)} (z0 : z ≠ 0) (hz : ∀ f, 0 ≤ l f ⬝ᵥ z) (hm : ∀ f ∈ Mk, 0 < l f ⬝ᵥ z)
    (hW : ∀ ρ, Fa T ρ → ρ.Nonempty → ρ ≠ Set.univ → ¬ InA T Mk ρ → 0 ≤ (al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ z) {σ τ : Set V} (h : Fa T σ) (h' : Fa T τ) (n : σ ≠ Set.univ) (n' : τ ≠ Set.univ)
    (tσ : (al T l σ - e (rk x σ) • al T l (σ ∩ mA T Mk)) ⬝ᵥ z = 0) (tτ : (al T l τ - e (rk x τ) • al T l (τ ∩ mA T Mk)) ⬝ᵥ z = 0) : σ ⊆ τ ∨ τ ⊆ σ := by
  by_contra q
  push Not at q
  have v := (fa_vf P tb _).1 h
  have v' := (fa_vf P tb _).1 h'
  have vi := inter_face v v'
  have hi := (fa_vf P tb _).2 vi
  have ni : σ ∩ τ ≠ Set.univ := fun k => n (Set.univ_subset_iff.1 (k ▸ Set.inter_subset_left))
  have r1 := face_rk_lt vi (lt_of_le_of_ne Set.inter_subset_left fun k => q.1 (k ▸ Set.inter_subset_right))
  have r2 := face_rk_lt vi (lt_of_le_of_ne Set.inter_subset_right fun k => q.2 (k ▸ Set.inter_subset_left))
  have r3 := face_rk_lt v (lt_of_le_of_ne (Set.subset_univ _) n)
  rw [ru P] at r3
  set m := rk x (σ ∩ τ) with hm'
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero] at tσ tτ
  set Q := al T l (σ ∩ τ ∩ mA T Mk) ⬝ᵥ z with hQ
  -- α_(ρ_𝒜) > 0 for ρ = σ ∩ τ
  have Q0 : 0 < Q := by
    rcases one _ hi ni with k | ⟨f, hf, k⟩
    · rw [hQ, k]; exact lt_of_le_of_ne (al_nn hz _) fun q => z0 (sig0 P tb hz q.symm)
    · exact lt_of_lt_of_le (hm f hf) (al_ge hz k)
  have pm := Sg.ep m (by omega)
  have up : ∀ {ρ : Set V}, σ ∩ τ ⊆ ρ → m < rk x ρ → rk x ρ ≤ D + 1 → al T l ρ ⬝ᵥ z = e (rk x ρ) * (al T l (ρ ∩ mA T Mk) ⬝ᵥ z) → al T l ρ ⬝ᵥ z ≤ e m * t * Q := fun {ρ} s r r' q => by
    rw [q]; exact mul_le_mul (Sg.dn _ r r') (al_anti hz fun v hv => ⟨s hv.1, hv.2⟩) (al_nn hz _) (mul_pos pm Sg.p).le
  have a1 := up Set.inter_subset_left r1 (by omega) tσ
  have a2 := up Set.inter_subset_right r2 (by have := face_rk_lt v' (lt_of_le_of_ne (Set.subset_univ _) n'); rw [ru P] at this; omega) tτ
  -- the comparison on X
  have a3 : al T l (σ ∩ τ) ⬝ᵥ z ≤ C * (al T l σ ⬝ᵥ z + al T l τ ⬝ᵥ z) := by
    obtain ⟨b, b0, hb⟩ := P.comp z hz
    rw [hb, sdt, sdt, sdt, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have := mul_le_mul_of_nonneg_left (Sg.c σ τ h h' u) (b0 u)
    linarith
  -- the lower bound
  have a4 : e m * Q ≤ al T l (σ ∩ τ) ⬝ᵥ z := by
    have o1 : e m ≤ 1 := by
      rcases Nat.eq_zero_or_pos m with k | k
      · rw [k, Sg.e0]
      · have := Sg.dn (j := 0) m k (by omega)
        rw [Sg.e0, one_mul] at this; exact this.trans Sg.o.le
    by_cases q0 : σ ∩ τ = ∅
    · rw [hQ, q0, Set.empty_inter]
      exact mul_le_of_le_one_left (al_nn hz _) o1
    by_cases q1 : InA T Mk (σ ∩ τ)
    · obtain ⟨f, hf, k⟩ := q1
      rw [hQ, show σ ∩ τ ∩ mA T Mk = σ ∩ τ from Set.inter_eq_left.2 fun v hv => ⟨f, hf, k hv⟩]
      exact mul_le_of_le_one_left (al_nn hz _) o1
    · have := hW _ hi (Set.nonempty_iff_ne_empty.2 q0) ni q1
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at this
      linarith
  have C0 : 0 ≤ C := by
    by_contra k
    have := al_nn hz (T := T) (σ ∩ τ)
    have k1 := al_nn hz (T := T) σ
    have k2 := al_nn hz (T := T) τ
    have k3 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 k).le (add_nonneg k1 k2)
    linarith [mul_pos pm Q0]
  have a5 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) C0
  have a6 : e m * Q ≤ 2 * C * t * (e m * Q) := by
    calc _ ≤ _ := a4.trans (a3.trans a5)
      _ = _ := by ring
  nlinarith [mul_pos pm Q0, Sg.h]

end signs


/-! ## 5. The polytope X' (the assembly has the text of the library; the facts about small t are the new ones) -/
section pol

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ} {w : Flg T Mk D → Fin (D + 1) → V} {C tt : ℝ} {e : ℕ → ℝ}

variable (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (Sg : Sm x l T Mk w C tt e)
  (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) (hD : 2 ≤ D)

include P tb Sg one

/-- THE TABLE OF X' -/
theorem sgn (ψ : Nm T Mk) (i : Vx T Mk D) : 0 ≤ Wf T Mk l (rk x) e ψ ⬝ᵥ Xv x l T Mk e i ∧ (Wf T Mk l (rk x) e ψ ⬝ᵥ Xv x l T Mk e i = 0 ↔ Tb T Mk D ψ i) := by
  rcases ψ with ⟨ρ, h, ne, nu, n⟩ | ⟨f, hf⟩ <;> rcases i with ⟨a, ha⟩ | φ
  · exact mk_sg P tb Sg h ne nu ha
  · by_cases k : ∃ i, 1 ≤ i ∧ i ≤ D + 1 ∧ φ.1 i = ρ
    · have : Wf T Mk l (rk x) e (.inl ⟨ρ, h, ne, nu, n⟩) ⬝ᵥ Xv x l T Mk e (.inr φ) = 0 := by
        obtain ⟨i, i1, i2, rfl⟩ := k
        show (al T l (φ.1 i) - e (rk x (φ.1 i)) • al T l (φ.1 i ∩ mA T Mk)) ⬝ᵥ uu T Mk l e φ.1 = 0
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, flg_rk P tb φ (by omega), (uu_eq P tb Sg φ).2 i i1 i2, sub_self]
      exact ⟨this.ge, iff_of_true this k⟩
    · have : 0 < Wf T Mk l (rk x) e (.inl ⟨ρ, h, ne, nu, n⟩) ⬝ᵥ Xv x l T Mk e (.inr φ) := by
        show 0 < (al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ uu T Mk l e φ.1
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        exact (uu_pos P tb Sg φ h ne.ne_empty nu fun i i1 i2 q => k ⟨i, i1, i2, q⟩).2
      exact ⟨this.le, iff_of_false this.ne' k⟩
  · exact ⟨P.nn f a, tb f a⟩
  · have : 0 < l f ⬝ᵥ uu T Mk l e φ.1 := by
      rw [← al_fac P tb f]
      refine (uu_pos P tb Sg φ ((fa_vf P tb _).2 (vfac P tb f)) (fun q => ?_) (fac_ne P tb f) fun i i1 i2 q => ?_).1
      · have := rfac P tb f; rw [q, rk_empty] at this; omega
      · exact φ.2.2.2.2 ⟨f, hf, by rw [← q]; exact fl_mono (flg_fl P tb φ) i1⟩
    exact ⟨this.le, iff_of_false this.ne' not_false⟩

omit one in
theorem wnm (φ : Flg T Mk D) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ D + 1) (z : EV (D + 2)) : Wf T Mk l (rk x) e (nm φ k h1 h2) ⬝ᵥ z = (R1 T Mk l e φ.1 *ᵥ z) ⟨k, by omega⟩ := by
  rw [r1_iff k h1 h2]
  show (al T l (φ.1 k) - e (rk x (φ.1 k)) • al T l (φ.1 k ∩ mA T Mk)) ⬝ᵥ z = _
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, flg_rk P tb φ (by omega)]

omit one in
/-- the forms of a flag determine u_φ up to a factor -/
theorem ray_u (φ : Flg T Mk D) {z : EV (D + 2)} (h : ∀ k (h1 : 1 ≤ k) (h2 : k ≤ D + 1), Wf T Mk l (rk x) e (nm φ k h1 h2) ⬝ᵥ z = 0) : z = (al T l (φ.1 0) ⬝ᵥ z) • uu T Mk l e φ.1 := by
  have u := uu_eq P tb Sg φ
  rw [← sub_eq_zero]
  refine r1_inj P tb Sg φ ?_ fun i i1 i2 => ?_
  · rw [dotProduct_sub, dotProduct_smul, u.1, smul_eq_mul, mul_one, sub_self]
  · have := h i i1 i2
    rw [wnm P tb Sg, r1_iff i i1 i2, sub_eq_zero] at this
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, this, u.2 i i1 i2]; simp only [smul_eq_mul]; ring

omit one in
theorem sg_u (φ : Flg T Mk D) : al T l ∅ ⬝ᵥ uu T Mk l e φ.1 = 1 := by have := (uu_eq P tb Sg φ).1; rwa [φ.2.1] at this

omit Sg one in
theorem sg_x (v : V) : 0 < al T l ∅ ⬝ᵥ x v := al_pos P tb ((fa_vf P tb _).2 (v0 P)) (Set.notMem_empty v)

omit one in
theorem sg_v (i : Vx T Mk D) : 0 < al T l ∅ ⬝ᵥ Xv x l T Mk e i := by
  rcases i with a | φ
  · exact sg_x P tb a.1
  · show 0 < al T l ∅ ⬝ᵥ uu T Mk l e φ.1
    rw [sg_u P tb Sg]; exact one_pos

omit Sg in
/-- an unmarked facet as a name -/
theorem fnm (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) {f : Φ} (hf : f ∉ Mk) : Fa T (Zf T f) ∧ (Zf T f).Nonempty ∧ Zf T f ≠ Set.univ ∧ ¬ InA T Mk (Zf T f) :=
  ⟨(fa_vf P tb _).2 (vfac P tb f), Set.nonempty_iff_ne_empty.2 fun q => by have := rfac P tb f; rw [q, rk_empty] at this; omega, fac_ne P tb f, fun ⟨g, hg, h⟩ => hf (by rw [← fac_le P tb h]; exact hg)⟩

omit one in
/-- W_G = l_G for the facets G that are not marked -/
theorem wfac {f : Φ} (h) : Wf T Mk l (rk x) e (.inl ⟨Zf T f, h⟩) = l f := by
  show al T l (Zf T f) - e (rk x (Zf T f)) • al T l (Zf T f ∩ mA T Mk) = l f
  rw [rfac P tb f, Sg.et, zero_smul, sub_zero, al_fac P tb]

include dis

/-- X' is in X -/
theorem sub {z : EV (D + 2)} (h : ∀ ψ, 0 ≤ Wf T Mk l (rk x) e ψ ⬝ᵥ z) (f : Φ) : 0 ≤ l f ⬝ᵥ z := by
  by_cases q : f ∈ Mk
  · exact h (.inr ⟨f, q⟩)
  · have := h (.inl ⟨_, fnm P tb one dis q⟩)
    rwa [wfac P tb Sg] at this

include hD in
omit Sg in
/-- (P3), the edge: an edge E of X that leaves the marked facet F at a; so E is not marked and E ∩ F = {a} -/
theorem p3face {a : V} (ha : a ∈ mA T Mk) : ∃ τ, Fa T τ ∧ a ∈ τ ∧ τ ≠ Set.univ ∧ ¬ InA T Mk τ ∧ rk x τ ≤ D := by
  obtain ⟨F, hF, aF⟩ := ha
  obtain ⟨va, ra⟩ := v1 P tb a
  obtain ⟨E, e1, e2, -, e3, e4⟩ := diamond va (vfac P tb F) (vf_univ x) (Set.singleton_subset_iff.2 aF) (lt_of_le_of_ne (Set.subset_univ _) (fac_ne P tb F))
  rw [ra] at e4
  have aE : a ∈ E := e2.1 rfl
  refine ⟨E, (fa_vf P tb _).2 e1, aE, fun q => ?_, fun ⟨g, hg, k⟩ => ?_, by omega⟩
  · rw [q, ru P] at e4; omega
  · have : g = F := dis g hg F hF a (k aE) aF
    subst this
    exact e2.2 fun u hu => e3 u hu (k hu)

include hD in
/-- (P3) -/
theorem p3 (a : {v // v ∈ mA T Mk}) (z : EV (D + 2)) (h : ∀ ψ : Nm T Mk, Tb T Mk D ψ (.inl a) → (∃ g, Tb T Mk D ψ (.inr g)) → Wf T Mk l (rk x) e ψ ⬝ᵥ z = 0) : ∃ c : ℝ, z = c • x a.1 := by
  classical
  obtain ⟨a, F, hF, aF⟩ := a
  have h' : ∀ ρ (k : Fa T ρ ∧ ρ.Nonempty ∧ ρ ≠ Set.univ ∧ ¬ InA T Mk ρ), a ∈ ρ → Wf T Mk l (rk x) e (.inl ⟨ρ, k⟩) ⬝ᵥ z = 0 := fun ρ k ha => by
    obtain ⟨φ, i, i1, i2, q⟩ := flr P tb one ⟨ρ, k⟩
    exact h _ ha ⟨φ, by rw [← q]; exact (tb_nm P tb φ φ i1 i2).2 rfl⟩
  have g1 : ∀ f, f ∉ Mk → T f a → l f ⬝ᵥ z = 0 := fun f hf fa => by
    have := h' _ (fnm P tb one dis hf) fa
    rwa [wfac P tb Sg] at this
  have uq : ∀ f ∈ Mk, T f a → f = F := fun f hf fa => dis f hf F hF a fa aF
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := p3face P tb one dis hD ⟨F, hF, aF⟩
  have e0 := Sg.ep _ t5
  have := h' τ ⟨t1, ⟨a, t2⟩, t3, t4⟩ t2
  have t : (al T l τ - e (rk x τ) • al T l (τ ∩ mA T Mk)) ⬝ᵥ z = 0 := this
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at t
  have z1 : al T l τ ⬝ᵥ z = 0 := by
    rw [al_dot]
    refine Finset.sum_eq_zero fun f _ => ?_
    split_ifs with q
    · by_cases m : f ∈ Mk
      · exact (t4 ⟨f, m, q⟩).elim
      · exact g1 f m (q t2)
    · rfl
  have am : a ∈ τ ∩ mA T Mk := ⟨t2, F, hF, aF⟩
  have z2 : al T l (τ ∩ mA T Mk) ⬝ᵥ z = l F ⬝ᵥ z := by
    have sF : τ ∩ mA T Mk ⊆ Zf T F := by
      rcases one τ t1 t3 with q | ⟨f, hf, q⟩
      · rw [q] at am; exact am.elim
      · rw [← uq f hf (q am)]; exact q
    rw [al_dot, Finset.sum_eq_single F (fun f _ hf => ?_) fun h => (h (Finset.mem_univ _)).elim, ite_eq_left sF]
    split_ifs with q
    · by_cases m : f ∈ Mk
      · exact (hf (uq f m (q am))).elim
      · exact g1 f m (q am)
    · rfl
  rw [z1, z2, zero_sub, neg_eq_zero] at t
  have zF := (mul_eq_zero.1 t).resolve_left e0.ne'
  refine P.kv a z fun f hf => ?_
  have fa := (tb f a).1 hf
  by_cases m : f ∈ Mk
  · rw [uq f m fa]; exact zF
  · exact g1 f m fa

include hD in
/-- X' IS A POLYTOPE with the vertices `Vx` and the facets `Nm` -/
theorem pol' (ne : ∃ q, q ∉ mA T Mk) : Pol (Xv x l T Mk e) (Wf T Mk l (rk x) e) := by
  classical
  have S := sgn P tb Sg one
  obtain ⟨φ0, -⟩ : ∃ φ : Flg T Mk D, True := by
    obtain ⟨q, hq⟩ := ne
    obtain ⟨φ, -⟩ := flq P tb hq ((fa_vf P tb _).2 (v1 P tb q).1) rfl
    exact ⟨φ, trivial⟩
  have kf : ∀ ψ y, (∀ i, Wf T Mk l (rk x) e ψ ⬝ᵥ Xv x l T Mk e i = 0 → y ⬝ᵥ Xv x l T Mk e i = 0) → ∃ c : ℝ, y = c • Wf T Mk l (rk x) e ψ := by
    rintro (ρ | f) g hg
    · obtain ⟨φ, k, k1, k2, q⟩ := flr P tb one ρ
      rw [← q] at hg ⊢
      let c := g ᵥ* PT4.Pa.iv (R1 T Mk l e φ.1)
      have hc : ∀ z, g ⬝ᵥ z = ∑ j, c j * (R1 T Mk l e φ.1 *ᵥ z) j := fun z => by
        show _ = c ⬝ᵥ _
        rw [dotProduct_mulVec, vecMul_vecMul, PT4.Pa.iv_mul (det1 P tb Sg φ), vecMul_one]
      have hu : R1 T Mk l e φ.1 *ᵥ uu T Mk l e φ.1 = Pi.single 0 1 := by unfold uu; rw [mulVec_mulVec, mul_iv (det1 P tb Sg φ), one_mulVec]
      have c0 : c 0 = 0 := by
        have h := hg (.inr φ) ((S _ _).2.2 ((tb_nm P tb φ φ k1 k2).2 rfl))
        have h : g ⬝ᵥ uu T Mk l e φ.1 = 0 := h
        rw [hc, hu, Finset.sum_eq_single (0 : Fin (D + 2)) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, mul_one] at h
        exact h
      have cj : ∀ j : Fin (D + 2), j.1 ≠ k → c j = 0 := fun j hj => by
        by_cases j0 : j.1 = 0
        · rw [show j = 0 from Fin.ext j0]; exact c0
        obtain ⟨i, i1, i2⟩ := edg P tb φ (k := j.1) (by omega) (by omega)
        have h := hg i ((S _ _).2.2 (i1 k k1 k2 (Ne.symm hj)))
        rw [hc, Finset.sum_eq_single j (fun j' _ hj' => ?_) (fun h => (h (Finset.mem_univ _)).elim)] at h
        · refine (mul_eq_zero.1 h).resolve_right fun t => i2 ((S _ _).2.1 ?_)
          rw [wnm P tb Sg]; exact t
        · by_cases j0' : j'.1 = 0
          · rw [show j' = 0 from Fin.ext j0', c0, zero_mul]
          · have := (S _ _).2.2 (i1 j'.1 (by omega) (by omega) fun t => hj' (Fin.ext t))
            rw [wnm P tb Sg] at this
            rw [this, mul_zero]
      refine ⟨c ⟨k, by omega⟩, dotProduct_eq _ _ fun z => ?_⟩
      rw [hc, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (D + 2)) (fun j _ hj => by rw [cj j fun t => hj (Fin.ext t), zero_mul]) (fun h => (h (Finset.mem_univ _)).elim), smul_dotProduct, smul_eq_mul, wnm P tb Sg]
    · exact P.kf f.1 g fun v hv => hg (.inl ⟨v, f.1, f.2, (tb _ _).1 hv⟩) hv
  have fu : ∀ (f : {f // f ∈ Mk}) (φ : Flg T Mk D), 0 < l f.1 ⬝ᵥ uu T Mk l e φ.1 := fun f φ => lt_of_le_of_ne (S (.inr f) (.inr φ)).1 fun t => ((S (.inr f) (.inr φ)).2.1 t.symm).elim
  have nz : ∀ ψ, ∃ i, 0 < Wf T Mk l (rk x) e ψ ⬝ᵥ Xv x l T Mk e i := by
    rintro (ρ | f)
    · obtain ⟨φ, k, k1, k2, q⟩ := flr P tb one ρ
      obtain ⟨i, -, i2⟩ := edg P tb φ k1 k2
      rw [q] at i2
      exact ⟨i, lt_of_le_of_ne (S _ _).1 fun t => i2 ((S _ _).2.1 t.symm)⟩
    · exact ⟨.inr φ0, fu f φ0⟩
  refine ⟨fun ψ i => (S ψ i).1, ⟨al T l ∅, sg_v P tb Sg⟩, nz, ?_, kf, ?_, ?_, ?_⟩
  · -- kv
    rintro (a | φ) y hy
    · exact p3 P tb Sg one dis hD a y fun ψ h _ => hy ψ ((S _ _).2.2 h)
    · exact ⟨_, ray_u P tb Sg φ fun k k1 k2 => hy _ ((S _ _).2.2 ((tb_nm P tb φ φ k1 k2).2 rfl))⟩
  · -- iv
    have nx : ∀ i, Xv x l T Mk e i ≠ 0 := fun i q => by have := sg_v P tb Sg i; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this
    rintro (a | φ) (b | φ') c h
    · exact congrArg Sum.inl (Subtype.ext (P.iv a.1 b.1 c h))
    · obtain ⟨a, F, hF, aF⟩ := a
      have h : uu T Mk l e φ'.1 = c • x a := h
      have := fu ⟨F, hF⟩ φ'
      rw [h, dotProduct_smul, (tb F a).2 aF, smul_zero] at this
      exact absurd this (lt_irrefl _)
    · obtain ⟨b, F, hF, bF⟩ := b
      have h : x b = c • uu T Mk l e φ.1 := h
      have t := fu ⟨F, hF⟩ φ
      have := (tb F b).2 bF
      rw [h, dotProduct_smul, smul_eq_mul] at this
      have c0 := (mul_eq_zero.1 this).resolve_right t.ne'
      rw [c0, zero_smul] at h
      exact absurd h (nx (.inl ⟨b, F, hF, bF⟩))
    · refine congrArg Sum.inr (Subtype.ext (funext fun k => ?_))
      by_cases k0 : k = 0
      · rw [k0, φ.2.1, φ'.2.1]
      by_cases k1 : k ≤ D + 1
      · refine (tb_nm P tb φ φ' (by omega) k1).1 ((S _ _).2.1 ?_)
        rw [h, dotProduct_smul, (S _ _).2.2 ((tb_nm P tb φ φ (by omega) k1).2 rfl), smul_zero]
      · rw [φ.2.2.2.1 k (by omega), φ'.2.2.2.1 k (by omega)]
  · -- jf
    rintro (ρ | f) (ρ' | g) c h
    · obtain ⟨φ, k, k1, k2, q⟩ := flr P tb one ρ
      rw [← q] at h ⊢
      have t : Tb T Mk D (.inl ρ') (.inr φ) := (S _ _).2.1 (by rw [h, smul_dotProduct, (S _ _).2.2 ((tb_nm P tb φ φ k1 k2).2 rfl), smul_zero])
      obtain ⟨j, j1, j2, hj⟩ := t
      have q' : nm φ j j1 j2 = .inl ρ' := congrArg Sum.inl (Subtype.ext hj)
      by_cases jk : j = k
      · subst jk; rw [← q']
      · obtain ⟨i, i1, i2⟩ := edg P tb φ j1 j2
        refine (i2 ((S _ _).2.1 ?_)).elim
        rw [q', h, smul_dotProduct, (S _ _).2.2 (i1 k k1 k2 (Ne.symm jk)), smul_zero]
    · obtain ⟨φ, k, k1, k2, q⟩ := flr P tb one ρ
      rw [← q] at h
      have t := fu g φ
      have h : l g.1 = c • Wf T Mk l (rk x) e (nm φ k k1 k2) := h
      have o : Wf T Mk l (rk x) e (nm φ k k1 k2) ⬝ᵥ uu T Mk l e φ.1 = 0 := (S _ (.inr φ)).2.2 ((tb_nm P tb φ φ k1 k2).2 rfl)
      rw [h, smul_dotProduct, o, smul_zero] at t
      exact absurd t (lt_irrefl _)
    · obtain ⟨φ, k, k1, k2, q⟩ := flr P tb one ρ'
      obtain ⟨i, hi⟩ := nz (.inl ρ')
      rw [h, smul_dotProduct, smul_eq_mul] at hi
      have o : Wf T Mk l (rk x) e (.inl ρ') ⬝ᵥ uu T Mk l e φ.1 = 0 := by rw [← q]; exact (S _ (.inr φ)).2.2 ((tb_nm P tb φ φ k1 k2).2 rfl)
      rw [h, smul_dotProduct, smul_eq_mul] at o
      have c0 := (mul_eq_zero.1 o).resolve_right (fu f φ).ne'
      rw [c0, zero_mul] at hi
      exact absurd hi (lt_irrefl _)
    · exact congrArg Sum.inr (Subtype.ext (P.jf f.1 g.1 c h))
  · -- comp
    have sb : ∀ {z : EV (D + 2)}, (∀ ψ, 0 ≤ Wf T Mk l (rk x) e ψ ⬝ᵥ z) → ∀ f, 0 ≤ l f ⬝ᵥ z := fun h => sub P tb Sg one dis h
    refine PT4.Dm.Prm.raysB (Wf T Mk l (rk x) e) (fun y hy => sig0 P tb (sb fun ψ => (hy ψ).ge) ?_) (fun y => ∃ c : Vx T Mk D → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • Xv x l T Mk e i) ⟨0, fun _ => le_rfl, by simp⟩ ?_ ?_ ?_
    · refine le_antisymm ?_ (al_nn (sb fun ψ => (hy ψ).ge) _)
      have := al_nn (T := T) (sb (z := -y) fun ψ => by rw [dotProduct_neg, hy, neg_zero]) ∅
      rw [dotProduct_neg] at this; linarith
    · rintro y z ⟨c, c0, rfl⟩ ⟨d, d0, rfl⟩
      exact ⟨c + d, fun i => add_nonneg (c0 i) (d0 i), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm⟩
    · rintro s y s0 ⟨c, c0, rfl⟩
      exact ⟨s • c, fun i => mul_nonneg s0 (c0 i), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _⟩
    · intro y y0 hy ex
      have hX := sb hy
      by_cases mk : ∃ F ∈ Mk, l F ⬝ᵥ y = 0
      · -- y in a marked facet
        obtain ⟨F, hF, h0⟩ := mk
        obtain ⟨b, b0, hb⟩ := P.comp y hX
        rw [hb, sdt] at h0
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (b0 v) (P.nn F v)).1 h0
        refine ⟨fun i => match i with | .inl a => b a.1 | .inr _ => 0, fun i => by rcases i with a | φ; exacts [b0 _, le_rfl], ?_⟩
        rw [Fintype.sum_sum_type]
        simp only [zero_smul, Finset.sum_const_zero, add_zero]
        rw [hb]
        have e1 : ∑ v, b v • x v = ∑ v ∈ Finset.univ.filter (· ∈ mA T Mk), b v • x v := by
          refine (Finset.sum_filter_of_ne fun v _ hv => ?_).symm
          refine ⟨F, hF, (tb F v).1 ((mul_eq_zero.1 (h1 v (Finset.mem_univ _))).resolve_left fun q => hv (by rw [q, zero_smul]))⟩
        rw [e1]
        exact Finset.sum_subtype _ (fun v => by simp) fun v => b v • x v
      · push Not at mk
        have hm : ∀ f ∈ Mk, 0 < l f ⬝ᵥ y := fun f hf => lt_of_le_of_ne (hX f) (Ne.symm (mk f hf))
        let Tt : Finset (Nm T Mk) := Finset.univ.filter fun ψ => Wf T Mk l (rk x) e ψ ⬝ᵥ y = 0
        have big : D + 1 ≤ Tt.card := by
          by_contra q
          obtain ⟨z, z1, z2⟩ := PT4.Dm.Prm.moreB (Wf T Mk l (rk x) e) Tt (by omega) y0
          obtain ⟨c, hc⟩ := ex z fun ψ hψ => z1 ψ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ⟩)
          exact z2 c hc
        let rr : Nm T Mk → ℕ := fun ψ => match ψ with | .inl ρ => rk x ρ.1 | .inr _ => 0
        have isl : ∀ ψ ∈ Tt, ∃ ρ, ψ = .inl ρ ∧ Wf T Mk l (rk x) e (.inl ρ) ⬝ᵥ y = 0 := by
          rintro (ρ | f) h
          · exact ⟨ρ, rfl, (Finset.mem_filter.1 h).2⟩
          · exact absurd (Finset.mem_filter.1 h).2 (hm f.1 f.2).ne'
        have hW : ∀ ρ, Fa T ρ → ρ.Nonempty → ρ ≠ Set.univ → ¬ InA T Mk ρ → 0 ≤ (al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ y := fun ρ a b c d => hy (.inl ⟨ρ, a, b, c, d⟩)
        have chn : ∀ ρ ρ' : {τ : Set V // Fa T τ ∧ τ.Nonempty ∧ τ ≠ Set.univ ∧ ¬ InA T Mk τ}, Wf T Mk l (rk x) e (.inl ρ) ⬝ᵥ y = 0 → Wf T Mk l (rk x) e (.inl ρ') ⬝ᵥ y = 0 → ρ.1 ⊆ ρ'.1 ∨ ρ'.1 ⊆ ρ.1 := fun ρ ρ' h h' =>
          chn1 P tb Sg one y0 hX hm hW ρ.2.1 ρ'.2.1 ρ.2.2.2.1 ρ'.2.2.2.1 h h'
        have le : ∀ ρ ρ' : {τ : Set V // Fa T τ ∧ τ.Nonempty ∧ τ ≠ Set.univ ∧ ¬ InA T Mk τ}, Wf T Mk l (rk x) e (.inl ρ) ⬝ᵥ y = 0 → Wf T Mk l (rk x) e (.inl ρ') ⬝ᵥ y = 0 → rk x ρ.1 ≤ rk x ρ'.1 → ρ.1 ⊆ ρ'.1 := fun ρ ρ' h h' r => by
          rcases chn ρ ρ' h h' with q | q
          · exact q
          · rw [eq_of_rk ((fa_vf P tb _).1 ρ'.2.1) q r]
        have inj : Set.InjOn rr Tt := fun ψ h ψ' h' q => by
          obtain ⟨ρ, rfl, a⟩ := isl ψ h
          obtain ⟨ρ', rfl, a'⟩ := isl ψ' h'
          have q : rk x ρ.1 = rk x ρ'.1 := q
          exact congrArg Sum.inl (Subtype.ext (Set.Subset.antisymm (le _ _ a a' q.le) (le _ _ a' a q.ge)))
        have rng : ∀ ψ ∈ Tt, rr ψ ∈ Finset.Icc 1 (D + 1) := fun ψ h => by
          obtain ⟨ρ, rfl, a⟩ := isl ψ h
          have r1 := face_rk_lt (v0 P) (lt_of_le_of_ne (Set.empty_subset _) ρ.2.2.1.ne_empty.symm)
          have r2 := face_rk_lt ((fa_vf P tb _).1 ρ.2.1) (lt_of_le_of_ne (Set.subset_univ _) ρ.2.2.2.1)
          rw [ru P] at r2
          show rk x ρ.1 ∈ _
          rw [Finset.mem_Icc]; omega
        have img : Tt.image rr = Finset.Icc 1 (D + 1) := Finset.eq_of_subset_of_card_le (fun r h => by obtain ⟨ψ, h1, rfl⟩ := Finset.mem_image.1 h; exact rng ψ h1) (by
          rw [Finset.card_image_of_injOn inj, Nat.card_Icc]; omega)
        have all : ∀ r, 1 ≤ r ∧ r ≤ D + 1 → ∃ ρ : {τ : Set V // Fa T τ ∧ τ.Nonempty ∧ τ ≠ Set.univ ∧ ¬ InA T Mk τ}, Wf T Mk l (rk x) e (.inl ρ) ⬝ᵥ y = 0 ∧ rk x ρ.1 = r := fun r hr => by
          have : r ∈ Tt.image rr := by rw [img, Finset.mem_Icc]; exact hr
          obtain ⟨ψ, h1, h2⟩ := Finset.mem_image.1 this
          obtain ⟨ρ, rfl, a⟩ := isl ψ h1
          exact ⟨ρ, a, h2⟩
        choose ρ hρ hr using all
        let φ : ℕ → Set V := fun r => if h : 1 ≤ r ∧ r ≤ D + 1 then (ρ r h).1 else if r = 0 then ∅ else Set.univ
        have φ1 : ∀ r (h : 1 ≤ r ∧ r ≤ D + 1), φ r = (ρ r h).1 := fun r h => dite_eq_left h
        have φ0' : φ 0 = ∅ := by show (if h : 1 ≤ 0 ∧ 0 ≤ D + 1 then _ else if (0 : ℕ) = 0 then ∅ else Set.univ) = _; rw [dite_eq_right (by omega), ite_eq_left rfl]
        have φ2 : ∀ r, D + 2 ≤ r → φ r = Set.univ := fun r h => by show (if h : 1 ≤ r ∧ r ≤ D + 1 then _ else if r = 0 then ∅ else Set.univ) = _; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
        let ψ : Flg T Mk D := ⟨φ, φ0', fun i hi => by
          by_cases i0 : i = 0
          · subst i0
            rw [φ0', φ1 1 ⟨le_rfl, by omega⟩]
            exact ⟨(fa_vf P tb _).2 (v0 P), lt_of_le_of_ne (Set.empty_subset _) (ρ 1 ⟨le_rfl, by omega⟩).2.2.1.ne_empty.symm⟩
          have a : 1 ≤ i ∧ i ≤ D + 1 := by omega
          rw [φ1 i a]
          refine ⟨(ρ i a).2.1, ?_⟩
          by_cases i1 : i = D + 1
          · rw [φ2 (i + 1) (by omega)]; exact lt_of_le_of_ne (Set.subset_univ _) (ρ i a).2.2.2.1
          · have b : 1 ≤ i + 1 ∧ i + 1 ≤ D + 1 := by omega
            rw [φ1 (i + 1) b]
            exact lt_of_le_of_ne (le _ _ (hρ i a) (hρ _ b) (by rw [hr, hr]; omega)) fun q => by have := hr (i + 1) b; rw [← q, hr] at this; omega, φ2, by
          rw [φ1 1 ⟨le_rfl, by omega⟩]; exact (ρ 1 ⟨le_rfl, by omega⟩).2.2.2.2⟩
        have yu := ray_u P tb Sg ψ (z := y) fun k k1 k2 => by
          have : nm ψ k k1 k2 = .inl (ρ k ⟨k1, k2⟩) := congrArg Sum.inl (Subtype.ext (φ1 k ⟨k1, k2⟩))
          rw [this]; exact hρ k ⟨k1, k2⟩
        refine ⟨Pi.single (.inr ψ) (al T l (ψ.1 0) ⬝ᵥ y), fun i => ?_, ?_⟩
        · by_cases q : i = .inr ψ
          · subst q; rw [Pi.single_eq_same]; exact al_nn hX _
          · rw [Pi.single_eq_of_ne q]
        · rw [Finset.sum_eq_single (.inr ψ : Vx T Mk D) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]
          exact yu

end pol

/-! ## 6. (P2): exchange of flags -/
section dual

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}
variable (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v)

include P tb

theorem facet_over {τ : Set V} (h : Fa T τ) (n : τ ≠ Set.univ) : ∃ f, τ ⊆ Zf T f := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ τ := by by_contra q; push Not at q; exact n (Set.eq_univ_of_forall q)
  obtain ⟨f, h1, -⟩ := in_fac tb h hv; exact ⟨f, h1⟩

/-- the polar polytope: the facets as vertices and the vertices as facets -/
theorem polar : Pol l x := by
  classical
  have some_v : ∀ f, ∃ i, 0 < l f ⬝ᵥ x i := P.nz
  have some_f : ∀ i, ∃ f, 0 < l f ⬝ᵥ x i := fun i => by
    obtain ⟨f, -, h⟩ := in_fac tb ((fa_vf P tb _).2 (v0 P)) (Set.notMem_empty i)
    exact ⟨f, lt_of_le_of_ne (P.nn f i) fun q => h ((tb f i).1 q.symm)⟩
  refine ⟨fun i f => by rw [dotProduct_comm]; exact P.nn f i, ⟨∑ i, x i, fun f => ?_⟩, fun i => by obtain ⟨f, h⟩ := some_f i; exact ⟨f, by rwa [dotProduct_comm]⟩, fun f y h => P.kf f y fun i q => by rw [dotProduct_comm]; exact h i (by rwa [dotProduct_comm]),
    fun i y h => P.kv i y fun f q => by rw [dotProduct_comm]; exact h f (by rwa [dotProduct_comm]), P.jf, P.iv, ?_⟩
  · obtain ⟨i, hi⟩ := some_v f
    rw [sum_dotProduct]
    exact Finset.sum_pos' (fun i _ => by rw [dotProduct_comm]; exact P.nn f i) ⟨i, Finset.mem_univ i, by rwa [dotProduct_comm]⟩
  · have pt0 : ∀ y, (∀ i, x i ⬝ᵥ y = 0) → y = 0 := fun y hy => by
      have : ∀ z ∈ Submodule.span ℝ (Set.range x), z ⬝ᵥ y = 0 := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem z h => obtain ⟨i, rfl⟩ := h; exact hy i
        | zero => exact zero_dotProduct _
        | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
        | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
      exact dotProduct_self_eq_zero.1 (this y (by rw [PT4.Ca.pol_span P]; trivial))
    refine PT4.Dm.Prm.raysB x pt0 (fun y => ∃ c : Φ → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • l f) ⟨0, fun _ => le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro y z ⟨c, c0, rfl⟩ ⟨d, d0, rfl⟩
      exact ⟨c + d, fun i => add_nonneg (c0 i) (d0 i), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm⟩
    · rintro s y s0 ⟨c, c0, rfl⟩
      exact ⟨s • c, fun i => mul_nonneg s0 (c0 i), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _⟩
    · intro y y0 hy ex
      have vf : Vf x {i | x i ⬝ᵥ y = 0} := fcv.2 ⟨y, fun i h => by rw [dotProduct_comm]; exact h, fun i h => by rw [dotProduct_comm]; exact lt_of_le_of_ne (hy i) (Ne.symm h)⟩
      have nu : {i | x i ⬝ᵥ y = 0} ≠ Set.univ := fun q => by
        refine y0 (pt0 y fun i => ?_)
        have : i ∈ {i | x i ⬝ᵥ y = 0} := by rw [q]; trivial
        exact this
      obtain ⟨f, hf⟩ := facet_over P tb ((fa_vf P tb _).2 vf) nu
      obtain ⟨c, hc⟩ := ex (l f) fun i h => by rw [dotProduct_comm]; exact (tb f i).2 (hf h)
      obtain ⟨i, hi⟩ := P.nz f
      rw [hc, smul_dotProduct, smul_eq_mul, dotProduct_comm] at hi
      have cp : 0 < c := pos_of_mul_pos_left hi (hy i)
      refine ⟨Pi.single f c⁻¹, fun g => ?_, ?_⟩
      · by_cases q : g = f
        · subst q; rw [Pi.single_eq_same]; exact (inv_pos.2 cp).le
        · rw [Pi.single_eq_of_ne q]
      · rw [Finset.sum_eq_single f (fun g _ hg => by rw [Pi.single_eq_of_ne hg, zero_smul]) (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, hc, smul_smul, inv_mul_cancel₀ cp.ne', one_smul]

omit P tb in
/-- the flag of the polar polytope: the facets through the members, in the reverse order -/
def Rv (T : Φ → V → Prop) (D : ℕ) (φ : ℕ → Set V) : ℕ → Set Φ := fun j => if j ≤ D + 2 then {f | ∀ v ∈ φ (D + 2 - j), T f v} else Set.univ

theorem rv_fl {φ : ℕ → Set V} (h : Fl x (D + 2) φ) : Fl l (D + 2) (Rv T D φ) := by
  have P' := polar P tb
  have tb' : ∀ v f, x v ⬝ᵥ l f = 0 ↔ (fun v f => T f v) v f := fun v f => by rw [dotProduct_comm]; exact tb f v
  have e : ∀ j, j ≤ D + 2 → Rv T D φ j = {f | ∀ v ∈ φ (D + 2 - j), T f v} := fun j hj => ite_eq_left hj
  refine PT4.Dw.chn (ru P') (fun i hi => ⟨(fa_vf P' tb' _).1 ⟨φ (D + 2 - i), e i (by omega)⟩, ?_⟩) fun i hi => ?_
  · obtain ⟨m, hm⟩ : ∃ m, D + 2 - i = m + 1 := ⟨D + 1 - i, by omega⟩
    rw [e i (by omega), e (i + 1) (by omega), hm, show D + 2 - (i + 1) = m by omega]
    have c := (h.1 m (by omega)).2.1
    obtain ⟨u, hu, hu'⟩ := Set.exists_of_ssubset c
    obtain ⟨f, f1, f2⟩ := in_fac tb ((fa_vf P tb _).2 (h.vf m)) hu'
    exact ⟨fun f hf v hv => hf v (c.1 hv), fun q => f2 (q (show f ∈ {f | ∀ v ∈ φ m, T f v} from fun v hv => f1 hv) u hu)⟩
  · rcases Nat.lt_or_ge (D + 2) i with q | q
    · exact ite_eq_right (by omega)
    · rw [e i q, show D + 2 - i = 0 by omega, h.zero (v0 P) (ru P)]; exact Set.eq_univ_of_forall fun f v hv => hv.elim

/-- twice reversed -/
theorem rv_rv {φ : ℕ → Set V} (h : Fl x (D + 2) φ) : Rv (fun v f => T f v) D (Rv T D φ) = φ := by
  funext j
  by_cases q : j ≤ D + 2
  · show (if j ≤ D + 2 then _ else _) = _
    rw [ite_eq_left q]
    ext u; constructor
    · intro hu
      by_contra k
      obtain ⟨f, f1, f2⟩ := in_fac tb ((fa_vf P tb _).2 (h.vf j)) k
      refine f2 (hu f ?_)
      show f ∈ (if D + 2 - j ≤ D + 2 then _ else _)
      rw [ite_eq_left (by omega), show D + 2 - (D + 2 - j) = j by omega]
      exact fun v hv => f1 hv
    · intro hu f hf
      have hf : f ∈ (if D + 2 - j ≤ D + 2 then {f | ∀ v ∈ φ (D + 2 - (D + 2 - j)), T f v} else Set.univ) := hf
      rw [ite_eq_left (by omega), show D + 2 - (D + 2 - j) = j by omega] at hf
      exact hf u hu
  · show (if j ≤ D + 2 then _ else _) = _
    rw [ite_eq_right q, h.2 j (by omega)]

/-- FLAGS AT ONE VERTEX connect within its vertex figure: by exchanges at the places k ≥ 2 -/
theorem fig (Q : (ℕ → Set V) → Prop) (cl : ∀ k f f', 2 ≤ k → k ≤ D + 1 → Adj x (D + 2) k f f' → Q f → Q f') {f f' : ℕ → Set V} (hf : Fl x (D + 2) f) (hf' : Fl x (D + 2) f') (h1 : f 1 = f' 1) (q : Q f) : Q f' := by
  have P' := polar P tb
  have tb' : ∀ v f, x v ⬝ᵥ l f = 0 ↔ (fun v f => T f v) v f := fun v f => by rw [dotProduct_comm]; exact tb f v
  have := flag_conn (v0 P') (ru P') (fun g => Q (Rv (fun v f => T f v) D g)) (D + 1) (by omega) (fun j g g' hj A hg => by
      have jp := (A.pos (v0 P') (ru P')).1
      obtain ⟨a1, a2, a3, a4⟩ := A
      have b1 := rv_fl P' tb' a1
      have b2 := rv_fl P' tb' a2
      refine cl (D + 2 - j) _ _ (by omega) (by omega) ⟨b1, b2, fun k hk => ?_, fun e => a4 ?_⟩ hg
      · show (if k ≤ D + 2 then _ else _) = (if k ≤ D + 2 then _ else _)
        by_cases c : k ≤ D + 2
        · rw [ite_eq_left c, ite_eq_left c, a3 (D + 2 - k) (by omega)]
        · rw [ite_eq_right c, ite_eq_right c]
      · have r1 := rv_rv P' tb' a1
        have r2 := rv_rv P' tb' a2
        rw [← congrFun r1 j, ← congrFun r2 j]
        show (if j ≤ D + 2 then _ else _) = (if j ≤ D + 2 then _ else _)
        rw [ite_eq_left (by omega), ite_eq_left (by omega), e]) (Rv T D f) (Rv T D f') (rv_fl P tb hf) (rv_fl P tb hf') (fun i hi => by
      show (if i ≤ D + 2 then _ else _) = (if i ≤ D + 2 then _ else _)
      by_cases c : i ≤ D + 2
      · rw [ite_eq_left c, ite_eq_left c]
        by_cases c' : i = D + 1
        · rw [c', show D + 2 - (D + 1) = 1 by omega, h1]
        · rw [show D + 2 - i = 0 by omega, hf.zero (v0 P) (ru P), hf'.zero (v0 P) (ru P)]
      · rw [ite_eq_right c, ite_eq_right c]) (by show Q _; rw [rv_rv P tb hf]; exact q)
  have t : Q (Rv (fun v f => T f v) D (Rv T D f')) := this
  rwa [rv_rv P tb hf'] at t

/-- FLAGS DIFFERING ONCE GIVE NEIGHBOURS -/
theorem nb (hD : 2 ≤ D) {φ φ' : Flg T Mk D} {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ D + 1) (h : ∀ j, j ≠ k → φ'.1 j = φ.1 j) (n : φ'.1 k ≠ φ.1 k) : Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D) φ φ' := by
  have F := flg_fl P tb φ
  have F' := flg_fl P tb φ'
  have r := fun j (hj : j ≤ D + 2) => F.rk_eq (ru P) hj
  have r' := fun j (hj : j ≤ D + 2) => F'.rk_eq (ru P) hj
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have c1 : Cov x (φ.1 (m + 1)) (φ.1 (m + 2)) := F.1 (m + 1) (by omega)
  have c2 : Cov x (φ'.1 (m + 1)) (φ.1 (m + 2)) := by have := F'.1 (m + 1) (by omega); rwa [show m + 1 + 1 = m + 2 by omega, h (m + 2) (by omega)] at this
  have s1 : φ.1 m ⊆ φ.1 (m + 1) := fl_mono F (by omega)
  have s2 : φ.1 m ⊆ φ'.1 (m + 1) := by rw [← h m (by omega)]; exact fl_mono F' (by omega)
  have key : ∀ J, Cov x J (φ.1 (m + 2)) → φ.1 m ⊆ J → J = φ.1 (m + 1) ∨ J = φ'.1 (m + 1) := fun J hJ rJ =>
    two c1 c2 hJ (F.vf m) s1 s2 rJ (by rw [r m (by omega), r (m + 2) (by omega)]) (Ne.symm n)
  refine ⟨fun q => n (by rw [q]), fun u hu => ?_⟩
  have tight : ∀ j (j1 : 1 ≤ j) (j2 : j ≤ D + 1), j ≠ m + 1 → Tb T Mk D (nm φ j j1 j2) u := fun j j1 j2 hj => hu _ ((tb_nm P tb φ φ j1 j2).2 rfl) ((tb_nm P tb φ φ' j1 j2).2 (h j hj))
  rcases u with a | ψ
  · exfalso
    by_cases m0 : m = 0
    · subst m0
      have a2 : a.1 ∈ φ.1 2 := tight 2 (by omega) (by omega) (by omega)
      obtain ⟨va, ra⟩ := v1 P tb a.1
      have r2 := r 2 (by omega)
      have ca : Cov x {a.1} (φ.1 2) := ⟨va, lt_of_le_of_ne (Set.singleton_subset_iff.2 a2) (fun q => by rw [← q, ra] at r2; omega), by rw [ra, r2]⟩
      rcases key {a.1} ca (by rw [φ.2.1]; exact Set.empty_subset _) with q | q
      · exact unm P tb φ (a := a.1) (by rw [← show φ.1 (0 + 1) = φ.1 1 from rfl, ← q]; rfl) a.2
      · exact unm P tb φ' (a := a.1) (by rw [← show φ'.1 (0 + 1) = φ'.1 1 from rfl, ← q]; rfl) a.2
    · exact unm P tb φ (a := a.1) (tight 1 le_rfl (by omega) (by omega)) a.2
  · have H := flg_fl P tb ψ
    have e : ∀ j, j ≠ m + 1 → ψ.1 j = φ.1 j := fun j hj => by
      by_cases j0 : j = 0
      · rw [j0, ψ.2.1, φ.2.1]
      by_cases j2 : j ≤ D + 1
      · exact (tb_nm P tb φ ψ (by omega) j2).1 (tight j (by omega) j2 hj)
      · rw [ψ.2.2.2.1 j (by omega), φ.2.2.2.1 j (by omega)]
    have c3 : Cov x (ψ.1 (m + 1)) (φ.1 (m + 2)) := by have := H.1 (m + 1) (by omega); rwa [show m + 1 + 1 = m + 2 by omega, e (m + 2) (by omega)] at this
    have ext : ∀ χ : Flg T Mk D, (∀ j, j ≠ m + 1 → χ.1 j = φ.1 j) → ψ.1 (m + 1) = χ.1 (m + 1) → (Sum.inr ψ : Vx T Mk D) = .inr χ := fun χ hχ q => congrArg Sum.inr (Subtype.ext (funext fun j => by
      by_cases c : j = m + 1
      · rw [c, q]
      · rw [e j c, hχ j c]))
    rcases key _ c3 (by rw [← e m (by omega)]; exact fl_mono H (by omega)) with q | q
    · exact .inl (ext φ (fun _ _ => rfl) q)
    · exact .inr (ext φ' h q)

/-- the first member of a flag of X' is an unmarked vertex -/
theorem fst (φ : Flg T Mk D) : ∃ q, q ∉ mA T Mk ∧ φ.1 1 = {q} := by
  have F := flg_fl P tb φ
  obtain ⟨q, hq, -⟩ := Set.exists_of_ssubset (φ.2.2.1 0 (by omega)).2
  exact ⟨q, unm P tb φ hq, (r1_eq P tb (F.vf 1) (F.rk_eq (ru P) (by omega)) hq).symm⟩

/-- two flags of X' at one vertex -/
theorem at_v (hD : 2 ≤ D) {φ φ' : Flg T Mk D} (h : φ.1 1 = φ'.1 1) : Relation.ReflTransGen (Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D)) φ φ' := by
  refine fig P tb (fun f => ∀ ψ : Flg T Mk D, ψ.1 = f → Relation.ReflTransGen (Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D)) φ ψ) (fun k f f' k1 k2 A q ψ hψ => ?_) (flg_fl P tb φ) (flg_fl P tb φ') h (fun ψ hψ => by rw [Subtype.ext hψ]) φ' rfl
  obtain ⟨a1, a2, a3, a4⟩ := A
  have n1 : ¬ InA T Mk (f 1) := by rw [← a3 1 (by omega), ← hψ]; exact ψ.2.2.2.2
  have := q (ofFl P tb a1 n1) rfl
  exact this.tail (nb P tb hD (k := k) (by omega) k2 (fun j hj => by rw [hψ]; exact a3 j hj) (by rw [hψ]; exact a4))

/-- an edge of X with unmarked end points: an exchange of end points -/
theorem along (hD : 2 ≤ D) {q q' : V} (hq : q ∉ mA T Mk) (hq' : q' ∉ mA T Mk) (E : Ed T q q') : ∃ φ φ' : Flg T Mk D, φ.1 1 = {q} ∧ φ'.1 1 = {q'} ∧ Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D) φ φ' := by
  have fe : Fa T {u | ∀ f ∈ {f | T f q ∧ T f q'}, T f u} := ⟨_, rfl⟩
  have es : {u | ∀ f ∈ {f | T f q ∧ T f q'}, T f u} = {q, q'} := by
    ext u; constructor
    · intro h; rcases E.2 u fun f a b => h f ⟨a, b⟩ with k | k
      · exact .inl k
      · exact .inr k
    · rintro (rfl | rfl) f h
      exacts [h.1, h.2]
  rw [es] at fe
  have ve := (fa_vf P tb _).1 fe
  obtain ⟨v1q, r1q⟩ := v1 P tb q
  obtain ⟨v1q', r1q'⟩ := v1 P tb q'
  have r2 : rk x {q, q'} = 2 := by
    have a := face_rk_lt v1q (K := {q, q'}) ⟨fun u h => .inl h, fun h => E.1 (h (.inr rfl)).symm⟩
    have b : rk x {q, q'} ≤ 2 := by
      unfold rk
      classical
      calc _ = finrank ℝ (Submodule.span ℝ ((({q, q'} : Finset V).image x : Finset (EV (D + 2))) : Set (EV (D + 2)))) := by rw [Finset.coe_image, Finset.coe_pair]
        _ ≤ _ := (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans Finset.card_le_two)
    omega
  obtain ⟨f, h1, h2, h3⟩ := flag2 P v1q ve (fun u h => .inl h)
  rw [r1q] at h2; rw [r2] at h3
  obtain ⟨f', a1, a2, a3, a4⟩ := nbr P h1 (k := 1) le_rfl (by omega)
  have e1 : f' 1 = {q'} := by
    have s : f' 1 ⊆ {q, q'} := by rw [← h3, ← a3 2 (by omega)]; exact fl_mono a2 (by omega)
    have r := a2.rk_eq (ru P) (show 1 ≤ D + 2 by omega)
    have ne : (f' 1).Nonempty := Set.nonempty_iff_ne_empty.2 fun k => by rw [k, rk_empty] at r; omega
    obtain ⟨u, hu⟩ := ne
    have e := r1_eq P tb (a2.vf 1) r hu
    rcases s hu with k | k
    · subst k; exact (a4 (by rw [h2, e])).elim
    · have k : u = q' := k
      rw [← e, k]
  have n1 : ¬ InA T Mk (f 1) := by rw [h2]; rintro ⟨g, hg, k⟩; exact hq ⟨g, hg, k rfl⟩
  have n2 : ¬ InA T Mk (f' 1) := by rw [e1]; rintro ⟨g, hg, k⟩; exact hq' ⟨g, hg, k rfl⟩
  exact ⟨ofFl P tb h1 n1, ofFl P tb a2 n2, h2, e1, nb P tb hD (k := 1) le_rfl (by omega) a3 a4⟩

/-- (P2) -/
theorem p2 (hD : 2 ≤ D) (con : ∀ q q', q ∉ mA T Mk → q' ∉ mA T Mk → Relation.ReflTransGen (fun u u' => u ∉ mA T Mk ∧ u' ∉ mA T Mk ∧ Ed T u u') q q') {q q' : V} (hq : q ∉ mA T Mk) (hq' : q' ∉ mA T Mk) (E : Ed T q q') :
    (∀ g g', Relation.ReflTransGen (Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D)) g g') ∧ ∃ g g', Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D) g g' := by
  refine ⟨fun g g' => ?_, ?_⟩
  · obtain ⟨a, ha, ga⟩ := fst P tb g
    obtain ⟨b, hb, gb⟩ := fst P tb g'
    have key : ∀ c, Relation.ReflTransGen (fun u u' => u ∉ mA T Mk ∧ u' ∉ mA T Mk ∧ Ed T u u') a c → ∀ g' : Flg T Mk D, g'.1 1 = {c} → Relation.ReflTransGen (Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D)) g g' := fun c h => by
      induction h with
      | refl => exact fun g' h => at_v P tb hD (by rw [ga, h])
      | tail _ h2 ih =>
        intro g' h
        obtain ⟨φ, φ', e1, e2, e⟩ := along P tb hD h2.1 h2.2.1 h2.2.2
        exact ((ih φ e1).tail e).trans (at_v P tb hD (by rw [e2, h]))
    exact key b (con a b ha hb) g' gb
  · obtain ⟨φ, φ', -, -, e⟩ := along P tb hD hq hq' E
    exact ⟨φ, φ', e⟩

end dual

/-! ## 7. The family -/
section family

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : Basic E H → V → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}

/-! ## 7. Any basic set S: a closed model -/
/-- finitely many further coordinates: the graph of a continuous g, cut out by equations and strict inequalities, is a model -/
theorem ext_many {σ r : Type} (E H : Finset (MvPolynomial σ ℚ)) {g : Basic E H → r → ℝ} (cg : Continuous g) (A B : Set (MvPolynomial (σ ⊕ r) ℚ)) (fA : A.Finite) (fB : B.Finite)
    (h : ∀ (y : Basic E H) (z : r → ℝ), ((∀ f ∈ A, ev (Sum.elim y.1 z) f = 0) ∧ ∀ f ∈ B, 0 < ev (Sum.elim y.1 z) f) ↔ z = g y) :
    ∃ (E' H' : Finset (MvPolynomial (σ ⊕ r) ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), PT4.Jc.IsModel E H E' H' θ ∧ ∀ y, y.1 = Sum.elim (θ y).1 (g (θ y)) := by
  classical
  have rn : ∀ (w : σ ⊕ r → ℝ) f, ev w (MvPolynomial.rename Sum.inl f) = ev (fun i => w (.inl i)) f := fun w f => by simp only [ev]; exact MvPolynomial.aeval_rename _ _ _
  have mem : ∀ w, w ∈ Basic (E.image (MvPolynomial.rename Sum.inl) ∪ fA.toFinset) (H.image (MvPolynomial.rename Sum.inl) ∪ fB.toFinset) ↔ (fun i => w (.inl i)) ∈ Basic E H ∧ (∀ f ∈ A, ev w f = 0) ∧ ∀ f ∈ B, 0 < ev w f := by
    intro w
    simp only [Basic, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and, Finset.forall_mem_image, rn, Set.Finite.mem_toFinset]
    tauto
  have eta : ∀ w : σ ⊕ r → ℝ, Sum.elim (fun i => w (.inl i)) (fun i => w (.inr i)) = w := fun w => by funext o; cases o <;> rfl
  have val : ∀ w : Basic (E.image (MvPolynomial.rename Sum.inl) ∪ fA.toFinset) (H.image (MvPolynomial.rename Sum.inl) ∪ fB.toFinset), (fun i => w.1 (.inr i)) = g ⟨_, ((mem w.1).1 w.2).1⟩ := fun w => by
    refine (h ⟨_, ((mem w.1).1 w.2).1⟩ _).1 ?_
    rw [eta]; exact ((mem w.1).1 w.2).2
  have back : ∀ w : Basic (E.image (MvPolynomial.rename Sum.inl) ∪ fA.toFinset) (H.image (MvPolynomial.rename Sum.inl) ∪ fB.toFinset), Sum.elim (fun i => w.1 (.inl i)) (g ⟨_, ((mem w.1).1 w.2).1⟩) = w.1 := fun w => by rw [← val w, eta]
  let θ : Basic (E.image (MvPolynomial.rename Sum.inl) ∪ fA.toFinset) (H.image (MvPolynomial.rename Sum.inl) ∪ fB.toFinset) ≃ₜ Basic E H :=
    { toFun := fun w => ⟨_, ((mem w.1).1 w.2).1⟩
      invFun := fun y => ⟨Sum.elim y.1 (g y), (mem _).2 ⟨y.2, (h y _).2 rfl⟩⟩
      left_inv := fun w => Subtype.ext (back w)
      right_inv := fun y => Subtype.ext rfl
      continuous_toFun := continuous_induced_rng.2 (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun o => by
        cases o with
        | inr i => exact (continuous_apply i).comp cg
        | inl i => exact (continuous_apply i).comp continuous_subtype_val) _ }
  exact ⟨_, _, θ, fun i => PT4.Fp.Reg.coord (Sum.inl i), fun w => (back w).symm⟩

/-- a closed model whose inverse is regular: one more coordinate z with z ∏ h = 1 -/
theorem closed_inv {σ : Type} (E H : Finset (MvPolynomial σ ℚ)) : ∃ (E' H' : Finset (MvPolynomial (σ ⊕ Unit) ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsClosed (Basic E' H') ∧ PT4.Jc.IsModel E H E' H' θ ∧ ∀ o, Reg E H fun y => (θ.symm y).1 o := by
  classical
  have evp : ∀ y : σ → ℝ, ev y (∏ h ∈ H, h) = ∏ h ∈ H, ev y h := fun y => by simp only [ev, map_prod]
  have pos : ∀ y : Basic E H, 0 < ev y.1 (∏ h ∈ H, h) := fun y => by rw [evp]; exact Finset.prod_pos fun h hh => y.2.2 h hh
  have cont : ∀ p : MvPolynomial σ ℚ, Continuous fun y : σ → ℝ => ev y p := fun p => by exact PT4.Ari.ev_cont p
  let g : Basic E H → Unit → ℝ := fun y _ => (ev y.1 (∏ h ∈ H, h))⁻¹
  let q : MvPolynomial (σ ⊕ Unit) ℚ := MvPolynomial.X (.inr ()) * MvPolynomial.rename Sum.inl (∏ h ∈ H, h) - 1
  have e1 : ∀ (y : σ → ℝ) (z : Unit → ℝ), ev (Sum.elim y z) q = z () * ev y (∏ h ∈ H, h) - 1 := fun y z => by
    simp only [ev, q, map_sub, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, Sum.elim_inr]; rfl
  obtain ⟨E', H', θ, m, back⟩ := ext_many E H (g := g) (continuous_pi fun _ => ((cont _).comp continuous_subtype_val).inv₀ fun y => (pos y).ne') {q} ∅ (Set.finite_singleton q) Set.finite_empty (fun y z => by
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_empty_iff_false, false_imp_iff, implies_true, and_true, e1]
    rw [sub_eq_zero]
    exact ⟨fun h => funext fun _ => eq_inv_of_mul_eq_one_left h, fun h => by rw [h]; exact inv_mul_cancel₀ (pos y).ne'⟩)
  have sy : ∀ y, (θ.symm y).1 = Sum.elim y.1 (g y) := fun y => by have := back (θ.symm y); rwa [Homeomorph.apply_symm_apply] at this
  refine ⟨E', H', θ, ?_, m, ?_⟩
  · have eq : Basic E' H' = {w | (∀ f ∈ E, ev (fun i => w (.inl i)) f = 0) ∧ (∀ f ∈ H, 0 ≤ ev (fun i => w (.inl i)) f) ∧ w (.inr ()) * ev (fun i => w (.inl i)) (∏ h ∈ H, h) = 1} := by
      ext w; constructor
      · intro hw
        have b := back ⟨w, hw⟩
        have b1 : (fun i => w (.inl i)) = (θ ⟨w, hw⟩).1 := funext fun i => congrFun b (.inl i)
        have b2 : w (.inr ()) = g (θ ⟨w, hw⟩) () := congrFun b (.inr ())
        show _ ∧ _ ∧ _
        rw [b1, b2]
        exact ⟨(θ ⟨w, hw⟩).2.1, fun f hf => ((θ ⟨w, hw⟩).2.2 f hf).le, inv_mul_cancel₀ (pos _).ne'⟩
      · rintro ⟨a, b, c⟩
        have hy : (fun i => w (.inl i)) ∈ Basic E H := ⟨a, fun f hf => lt_of_le_of_ne (b f hf) fun z => by
          rw [evp, Finset.prod_eq_zero hf z.symm, mul_zero] at c; exact zero_ne_one c⟩
        have : w = (θ.symm ⟨_, hy⟩).1 := by
          rw [sy]; funext o
          rcases o with i | ⟨⟩
          · rfl
          · exact eq_inv_of_mul_eq_one_left c
        rw [this]; exact (θ.symm _).2
    rw [eq]
    have cp : ∀ f : MvPolynomial σ ℚ, Continuous fun w : σ ⊕ Unit → ℝ => ev (fun i => w (.inl i)) f := fun f => (cont f).comp (continuous_pi fun i => continuous_apply (Sum.inl i))
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq (cp f) continuous_const).inter
      ((isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_le continuous_const (cp f)).inter
        (isClosed_eq ((continuous_apply _).mul (cp _)) continuous_const))
  · rintro (i | ⟨⟩)
    · simp only [sy, Sum.elim_inl]; exact PT4.Fp.Reg.coord i
    · simp only [sy, Sum.elim_inr]; exact Reg.inv (PT4.Fp.Reg.poly _) fun y => (pos y).ne'

/-- WHAT K GIVES, over a basic set in finitely many coordinates -/
theorem sm_fin (pol : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ T f v) (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a)
    (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (w : Flg T Mk D → Fin (D + 1) → V) (hw : ∀ φ, Vs φ (w φ)) :
    ∃ K : Basic E H → ℝ, Reg E H K ∧ (∀ y, 1 ≤ K y) ∧ ∀ y, ∃ C t, ∀ e, Ep D (K y) e → Sm (x y) (l y) T Mk w C t e := by
  obtain ⟨E', H', θ, cl, m, inv⟩ := closed_inv E H
  obtain ⟨C, C', N', C0, N0, h⟩ := sm_below (x := fun y => x (θ y)) (l := fun y => l (θ y)) cl (fun y => pol _) (fun y => tab _) (fun v a => PT4.Jm.pullM m (xr v a)) (fun f a => PT4.Jm.pullM m (lr f a)) one w hw
  let K : Basic E H → ℝ := fun y => (C' : ℝ) * (1 + ∑ i, (θ.symm y).1 i ^ 2) ^ N'
  have s1 : ∀ y : Basic E H, (1 : ℝ) ≤ 1 + ∑ i, (θ.symm y).1 i ^ 2 := fun y => by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((θ.symm y).1 i); linarith
  have K1 : ∀ y, 1 ≤ K y := fun y => by
    have a : (1 : ℝ) ≤ C' := by exact_mod_cast C0
    have b := one_le_pow₀ (n := N') (s1 y)
    show 1 ≤ (C' : ℝ) * _
    nlinarith
  refine ⟨K, ?_, K1, fun y => ⟨C (θ.symm y), (K y)⁻¹, fun e Ee => ?_⟩⟩
  · have a : Reg E H fun y => 1 + ∑ i, (θ.symm y).1 i ^ 2 := Reg.one.add (Reg.sum _ fun i => by simp only [sq]; exact (inv i).mul (inv i))
    have b : ∀ n : ℕ, Reg E H fun y => (1 + ∑ i, (θ.symm y).1 i ^ 2) ^ n := fun n => by
      induction n with
      | zero => simp only [pow_zero]; exact Reg.one
      | succ n ih => simp only [pow_succ]; exact ih.mul a
    have c : Reg E H fun _ => (C' : ℝ) := by have := Reg.const (E := E) (H := H) (C' : ℚ); push_cast at this; exact this
    exact c.mul (b N')
  · have k0 : 0 < K y := lt_of_lt_of_le one_pos (K1 y)
    have := h (θ.symm y) (K y)⁻¹ (inv_pos.2 k0) (by rw [one_div]) (inv_pos.2 k0) e Ee.z Ee.t Ee.p fun r hr => by
      rw [inv_mul_eq_div, le_div_iff₀ k0, mul_comm]; exact Ee.s r hr
    simpa only [Homeomorph.apply_symm_apply] using this

omit [Fintype s] in
/-- WHAT K GIVES, over any basic set: only the finitely many coordinates that occur in the equations, in x and in l matter; the others are put equal to 0 -/
theorem sm_any (pol : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ T f v) (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a)
    (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (w : Flg T Mk D → Fin (D + 1) → V) (hw : ∀ φ, Vs φ (w φ)) :
    ∃ K : Basic E H → ℝ, Reg E H K ∧ (∀ y, 1 ≤ K y) ∧ ∀ y, ∃ C t, ∀ e, Ep D (K y) e → Sm (x y) (l y) T Mk w C t e := by
  classical
  choose p q hx using xr
  choose p' q' hl using lr
  let A : Finset s := E.biUnion MvPolynomial.vars ∪ H.biUnion MvPolynomial.vars ∪ (Finset.univ : Finset (V × Fin (D + 2))).biUnion (fun k => (p k.1 k.2).vars ∪ (q k.1 k.2).vars) ∪ (Finset.univ : Finset (Φ × Fin (D + 2))).biUnion fun k => (p' k.1 k.2).vars ∪ (q' k.1 k.2).vars
  let ex : ({i // i ∈ A} → ℝ) → s → ℝ := fun z i => if h : i ∈ A then z ⟨i, h⟩ else 0
  let rs : (s → ℝ) → {i // i ∈ A} → ℝ := fun y i => y i.1
  let κ : MvPolynomial s ℚ → MvPolynomial {i // i ∈ A} ℚ := fun f => MvPolynomial.aeval (fun i => if h : i ∈ A then MvPolynomial.X ⟨i, h⟩ else 0) f
  have hκ : ∀ z f, ev z (κ f) = ev (ex z) f := fun z f => by
    have : (fun i => ev z (if h : i ∈ A then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial {i // i ∈ A} ℚ) else 0)) = ex z := funext fun i => by
      by_cases h : i ∈ A <;> simp [ev, ex, h]
    rw [← this]
    show MvPolynomial.aeval z (MvPolynomial.aeval _ f) = MvPolynomial.aeval _ f
    induction f using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C, AlgHom.commutes]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
  have same : ∀ (y : s → ℝ) f, f.vars ⊆ A → ev (ex (rs y)) f = ev y f := fun y f hf => by
    unfold ev
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
    refine MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
    simp only [ex, rs, hf hi, dite_true]
  have vE : ∀ f ∈ E, f.vars ⊆ A := fun f hf i hi => by
    simp only [A, Finset.mem_union, Finset.mem_biUnion]; exact .inl (.inl (.inl ⟨f, hf, hi⟩))
  have vH : ∀ f ∈ H, f.vars ⊆ A := fun f hf i hi => by
    simp only [A, Finset.mem_union, Finset.mem_biUnion]; exact .inl (.inl (.inr ⟨f, hf, hi⟩))
  have vx : ∀ v a, (p v a).vars ⊆ A ∧ (q v a).vars ⊆ A := fun v a => ⟨fun i hi => by
    simp only [A, Finset.mem_union, Finset.mem_biUnion]; exact .inl (.inr ⟨(v, a), Finset.mem_univ _, .inl hi⟩), fun i hi => by
    simp only [A, Finset.mem_union, Finset.mem_biUnion]; exact .inl (.inr ⟨(v, a), Finset.mem_univ _, .inr hi⟩)⟩
  have vl : ∀ v a, (p' v a).vars ⊆ A ∧ (q' v a).vars ⊆ A := fun v a => ⟨fun i hi => by
    simp only [A, Finset.mem_union, Finset.mem_biUnion]; exact .inr ⟨(v, a), Finset.mem_univ _, .inl hi⟩, fun i hi => by
    simp only [A, Finset.mem_union, Finset.mem_biUnion]; exact .inr ⟨(v, a), Finset.mem_univ _, .inr hi⟩⟩
  have up : ∀ z : Basic (E.image κ) (H.image κ), ex z.1 ∈ Basic E H := fun z => ⟨fun f hf => by rw [← hκ]; exact z.2.1 _ (Finset.mem_image_of_mem _ hf), fun f hf => by rw [← hκ]; exact z.2.2 _ (Finset.mem_image_of_mem _ hf)⟩
  have dn : ∀ y : Basic E H, rs y.1 ∈ Basic (E.image κ) (H.image κ) := fun y => by
    constructor
    · intro f hf; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      rw [hκ, same _ _ (vE g hg)]; exact y.2.1 g hg
    · intro f hf; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
      rw [hκ, same _ _ (vH g hg)]; exact y.2.2 g hg
  let u : Basic (E.image κ) (H.image κ) → Basic E H := fun z => ⟨_, up z⟩
  let r : Basic E H → Basic (E.image κ) (H.image κ) := fun y => ⟨_, dn y⟩
  have xe : ∀ y, x (u (r y)) = x y := fun y => funext fun v => funext fun a => by
    refine (hx v a (u (r y))).2.trans (Eq.trans ?_ (hx v a y).2.symm)
    show ev (ex (rs y.1)) _ / ev (ex (rs y.1)) _ = _
    rw [same _ _ (vx v a).1, same _ _ (vx v a).2]
  have le : ∀ y, l (u (r y)) = l y := fun y => funext fun v => funext fun a => by
    refine (hl v a (u (r y))).2.trans (Eq.trans ?_ (hl v a y).2.symm)
    show ev (ex (rs y.1)) _ / ev (ex (rs y.1)) _ = _
    rw [same _ _ (vl v a).1, same _ _ (vl v a).2]
  obtain ⟨K, ⟨a, b, hK⟩, K1, h⟩ := sm_fin (x := fun z => x (u z)) (l := fun z => l (u z)) (fun z => pol _) (fun z => tab _)
    (fun v i => ⟨κ (p v i), κ (q v i), fun z => by rw [hκ, hκ]; exact hx v i (u z)⟩) (fun v i => ⟨κ (p' v i), κ (q' v i), fun z => by rw [hκ, hκ]; exact hl v i (u z)⟩) one w hw
  have ren : ∀ (y : Basic E H) f, ev y.1 (MvPolynomial.rename Subtype.val f) = ev (r y).1 f := fun y f => by
    unfold ev; rw [MvPolynomial.aeval_rename]; rfl
  refine ⟨fun y => K (r y), ⟨MvPolynomial.rename Subtype.val a, MvPolynomial.rename Subtype.val b, fun y => by rw [ren, ren]; exact hK _⟩, fun y => K1 _, fun y => ?_⟩
  obtain ⟨C, t, k⟩ := h (r y)
  refine ⟨C, t, fun e Ee => ?_⟩
  have := k e Ee
  simpa only [xe, le] using this

omit [Fintype s] in
/-- (ii) of the preparation for the unmarked vertices: they are connected, since each facet meets one marked facet at most -/
theorem con_un {y0 : Basic E H} (hD : 2 ≤ D) (P : Pol (x y0) (l y0)) (tb : ∀ f v, l y0 f ⬝ᵥ x y0 v = 0 ↔ T f v) (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g)
    (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (q q' : V) (hq : q ∉ mA T Mk) (hq' : q' ∉ mA T Mk) : Relation.ReflTransGen (fun u u' => u ∉ mA T Mk ∧ u' ∉ mA T Mk ∧ Ed T u u') q q' := by
  let mk : Option {f // f ∈ Mk} → V → Prop := fun j v => match j with | none => False | some f => T f.1 v
  have m1 : ∀ u, PT4.Noc.Mk1 mk u ↔ u ∈ mA T Mk := fun u => by
    constructor
    · rintro ⟨_ | f, h⟩
      · exact h.elim
      · exact ⟨f.1, f.2, h⟩
    · rintro ⟨f, hf, h⟩; exact ⟨some ⟨f, hf⟩, h⟩
  obtain ⟨p, hp⟩ := P.pos
  have := PT4.Dg.con_any (mk := mk) (q := fun j => match j with | none => p | some f => l y0 f.1) (by omega) P tb (fun j u => by
      rcases j with _ | f
      · exact ⟨(hp u).le, iff_of_false (hp u).ne' id⟩
      · exact ⟨P.nn _ _, tb _ _⟩) (fun g => by
      rcases one _ ((fa_vf P tb _).2 (vfac P tb g)) (fac_ne P tb g) with k | ⟨f, hf, k⟩
      · refine ⟨none, ?_⟩
        rintro (_ | f') u h2 h3
        · rfl
        · have : u ∈ Zf T g ∩ mA T Mk := ⟨h2, f'.1, f'.2, h3⟩
          rw [k] at this; exact this.elim
      · refine ⟨some ⟨f, hf⟩, ?_⟩
        rintro (_ | f') u h2 h3
        · exact h3.elim
        · exact congrArg some (Subtype.ext (dis _ f'.2 _ hf u h3 (k ⟨h2, f'.1, f'.2, h3⟩)))) (u := q) (u' := q') (fun k => hq ((m1 q).1 k)) fun k => hq' ((m1 q').1 k)
  exact PL.M6.Prep.rt_mono (fun a b r => ⟨fun k => r.1 ((m1 a).2 k), fun k => r.2.1 ((m1 b).2 k), r.2.2⟩) this

omit [Fintype s] in
/-- **Step 7.b.** -/
theorem trunc (hD : 3 ≤ D) (pol : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ T f v) (xr : ∀ v a, Reg E H fun y => x y v a) (lr : ∀ f a, Reg E H fun y => l y f a) (y0 : Basic E H)
    (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (two : ∃ q q', q ∉ mA T Mk ∧ q' ∉ mA T Mk ∧ Ed T q q') :
    ∃ K : Basic E H → ℝ, Reg E H K ∧ (∀ y, 1 ≤ K y) ∧
      (∃ e : ℕ → Basic E H → ℝ, (∀ r, Reg E H (e r)) ∧ ∀ y, Ep D (K y) fun r => e r y) ∧
      ∀ e : ℕ → Basic E H → ℝ, (∀ r, Reg E H (e r)) → (∀ y, Ep D (K y) fun r => e r y) →
        TopFam E H (fun y => Xv (D := D) (x y) (l y) T Mk fun r => e r y) (fun y => Wf T Mk (l y) (rk (x y)) fun r => e r y) (Tb T Mk D) ∧
        (∀ y z, (∀ ψ, 0 ≤ Wf T Mk (l y) (rk (x y)) (fun r => e r y) ψ ⬝ᵥ z) → ∀ f, 0 ≤ l y f ⬝ᵥ z) ∧
        ∀ τ, Fa T τ → InA T Mk τ → Fa (Tb T Mk D) {i | ∃ a, i = .inl a ∧ a.1 ∈ τ} := by
  classical
  have hD2 : 2 ≤ D := by omega
  obtain ⟨q, q', hq, hq', hqq⟩ := two
  choose w hw using fun φ : Flg T Mk D => vs_ex φ
  obtain ⟨K, Kr, K1, hK⟩ := sm_any pol tab xr lr one w hw
  choose C t hS using hK
  -- e_i = t^(i+1) with t = 1 / K
  have Ki : Reg E H fun y => (K y)⁻¹ := Reg.inv Kr fun y => (lt_of_lt_of_le one_pos (K1 y)).ne'
  refine ⟨K, Kr, K1, ⟨fun r y => if r ≤ D then (K y)⁻¹ ^ r else 0, fun r => ?_, fun y => ?_⟩, fun e er Ee => ?_⟩
  · by_cases h : r ≤ D
    · simp only [h, ite_true]
      clear h
      induction r with
      | zero => simp only [pow_zero]; exact Reg.one
      | succ r ih => simp only [pow_succ]; exact ih.mul Ki
    · simp only [h, ite_false]; exact Reg.zero
  · have k0 : 0 < K y := lt_of_lt_of_le one_pos (K1 y)
    refine ⟨by simp, by simp, fun r h => by simp only [h, ite_true]; exact pow_pos (inv_pos.2 k0) _, fun r h => ?_⟩
    simp only [h, ite_true]
    split_ifs with h'
    · rw [pow_succ, mul_left_comm, mul_inv_cancel₀ k0.ne', mul_one]
    · rw [mul_zero]; exact (pow_pos (inv_pos.2 k0) _).le
  have Sg : ∀ y, Sm (x y) (l y) T Mk w (C y) (t y) fun r => e r y := fun y => hS y _ (Ee y)
  refine ⟨⟨fun y => pol' (pol y) (tab y) (Sg y) one dis hD2 ⟨q, hq⟩, fun y ψ i => (sgn (pol y) (tab y) (Sg y) one ψ i).2, ?_, ?_, p1 (pol y0) (tab y0), p2 (pol y0) (tab y0) hD2 (con_un hD2 (pol y0) (tab y0) dis one) hq hq' hqq, fun y a z h => p3 (pol y) (tab y) (Sg y) one dis hD2 a z h⟩,
    fun y z h f => sub (pol y) (tab y) (Sg y) one dis h f, fun τ h hA => mk_face h hA dis fun f hf => fnm (pol y0) (tab y0) one dis hf⟩
  · rintro (v | φ) a
    · exact xr v.1 a
    · show Reg E H fun y => uu T Mk (l y) (fun r => e r y) φ.1 a
      unfold uu; simp only [PL.M6.Trunc.col]
      refine Reg.iv (fun i j => ?_) (fun y => det1 (pol y) (tab y) (Sg y) φ) a 0
      show Reg E H fun y => al T (l y) (φ.1 i.1) j - (if i.1 = 0 then 0 else e i.1 y) * al T (l y) (φ.1 i.1 ∩ mA T Mk) j
      refine (al_reg lr _ _).sub (Reg.mul ?_ (al_reg lr _ _))
      by_cases h : i.1 = 0 <;> simp only [h, ite_true, ite_false]
      exacts [Reg.zero, er _]
  · rintro (ρ | f) a
    · have : (fun y => Wf T Mk (l y) (rk (x y)) (fun r => e r y) (.inl ρ) a) = fun y => al T (l y) ρ.1 a - e (rk (x y0) ρ.1) y * al T (l y) (ρ.1 ∩ mA T Mk) a := funext fun y => by
        rw [← rk_const pol tab y y0 ρ.2.1]; rfl
      rw [this]
      exact (al_reg lr _ _).sub ((er _).mul (al_reg lr _ _))
    · exact lr f.1 a

omit [Fintype s] in
/-- **Step 7.b after Step 7.a.** The preparation (Step 7.a) gives the hypotheses, and the truncated family is a carrier -/
theorem prep_trunc (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) {A : Type} [Fintype A] (u : Basic E H → A → Fin (D + 1) → ℝ) (wr : ∀ a k, Reg E H fun y => u y a k) (hw : ∀ y, PU6.IsPolytope (u y)) (wc : ∀ y y', PU6.IsCombIso (u y) (u y') (Equiv.refl A))
    (Nk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Nk, PT4Fin.IsFacet (u y) F) (dis : ∀ F ∈ Nk, ∀ F' ∈ Nk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U) (Mk : Set W) (e : ℕ → Basic E H → ℝ),
      PL.M6.Prep.Prepared u Nk x l Z i ∧ mA Z Mk = i '' ⋃₀ Nk ∧ (∀ r, Reg E H (e r)) ∧ (∀ y, Ep D 1 fun r => e r y) ∧
      TopFam E H (fun y => Xv (D := D) (x y) (l y) Z Mk fun r => e r y) (fun y => Wf Z Mk (l y) (rk (x y)) fun r => e r y) (Tb Z Mk D) := by
  obtain ⟨y0, hy0⟩ := ne
  obtain ⟨U, W, _, _, x, l, Z, i, R⟩ := PL.M6.Prep.prep D hD s E H ⟨y0, hy0⟩ A u wr hw wc Nk mk dis
  obtain ⟨h1, h2, h3, h4⟩ := prep_hyp dis R ⟨y0, hy0⟩
  obtain ⟨K, -, K1, ⟨e, er, Ee⟩, k⟩ := trunc hD R.pol R.tab R.xr R.lr ⟨y0, hy0⟩ h2 h3 h4
  refine ⟨U, W, inferInstance, inferInstance, x, l, Z, i, _, e, R, h1, er, fun y => ⟨(Ee y).z, (Ee y).t, (Ee y).p, fun r hr => ?_⟩, (k e er Ee).1⟩
  exact (mul_le_mul_of_nonneg_right (K1 y) ((Ee y).nn (by omega))).trans ((Ee y).s r hr)

end family

end MarkedFacetsShort.Truncation.Tr
