/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.TruncPolytope

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
trunc. One polytope first; C >= 1 bounds the finitely many values below and the inverses of the positive ones, and 16 (D + 2) C^4 e_(i+1) <= e_i (with e_(-1) = 1). (a) For a flag, with tau_(-1) = the empty face, the D + 2 forms alpha_(tau_i), i = -1, ..., D, are independent: a vector on which the forms with i >= k are 0 is in the span of tau_k, by induction from above. Let w_i be the dual basis. Then w_i is in the span of tau_(i+1). If rho is a face with tau_k in rho and tau_(k+1) not in rho, then alpha_rho(w_i) = 0 for i < k and alpha_rho(w_k) > 0, because the span of tau_k has codimension one in the span of tau_(k+1). (b) Let t_i = alpha_(tau_i)(u). The equations alpha_∅(u) = 1, W_(tau_i)(u) = 0 say t_(-1) = 1 and t_i = e_i alpha_((tau_i)_𝒜)(u) with u = sum t_i w_i. For small e the sum of the |t_i| is at most 2 |t_(-1)|; so the system has one solution u_phi, given by Cramer's rule, and |t_i| <= 2 C e_i. The face (tau_i)_𝒜 does not contain tau_0, so t_i >= e_i / (2 C). (c) For a face rho outside the flag let k be the last index with tau_k in rho. Then dim rho > k and 2 C^2 alpha_rho(u) >= (3/4) e_k, and e_(dim rho) alpha_(rho_𝒜)(u) <= 2 C e_(k+1). So W_rho(u) > 0, and also l_F(u) > 0. (d) At a marked vertex a the form W_tau is 0 if a is in tau, and positive if not. (e) Chain: as in part (1) of the printed proof, two tight forms at a point outside |𝒜| belong to comparable faces. (f) X' ⊆ X because W_G = l_G for the unmarked facets. The cone X' is the sum of its extreme rays. A point with l_F = 0 is a sum of vertices of F. At an extreme ray with all l_F > 0 at least D + 1 forms are tight; they are a chain, so they are a complete flag, and the ray is that of u_phi. (g) At u_phi, for each k there is a vertex with all forms of the flag tight but W_(tau_k): exchange tau_k (diamond property); if k = 0 and the new vertex is marked, take this vertex. So each W_tau is the form of a facet, once for each tau. (h) (P1) is the table. (P2): (P3) as in the paper, with a face tau of dimension less than D that contains a, not in 𝒜: the unmarked forms at a are zero, so W_tau = - e l_F, so l_F is zero too. (i) The family: the constant C is one regular function of y, 1 + the sum of z^2 + 1 and of 1 / z for the finitely many regular values z; so K = 16 (D + 2) C^4 is regular, and e_i = K^(-i-1) is a choice. The ranks of the faces do not depend on y.

=== STATEMENTS
* p1 : (P1)
* p2 : (P2): the graph of the vertices u_φ is connected and has an edge
* bdd : Finitely many regular functions have one regular bound; it bounds the inverses of those that are positive everywhere
* rk_const : The rank of a face does not depend on y
* mk_face : The marked faces stay faces of X'
* trunc : Truncation away from the marked facets. Note: `Basic E H` is any basic set S over the rational numbers, with a point y0 (the paper: S closed). The polytopes are given as pointed cones in R^(D+2) by vertices x and facet forms l with one table T (`Pol`); `Reg` are the quotients of polynomials with rational coefficients without a zero of the denominator on S. `Mk` is 𝓕, `mA` is |𝒜|, `InA` says that a face is in 𝒜, `al` is alpha, `Fa` are the faces as sets of vertices (the empty face and the polytope included). Hypotheses: `dis`, disjoint marked facets; `one`, (i) of Step st:prep; `two`, the edge in (ii) (the connectedness in (ii) is not needed). NUMBERING: e r here is e_(r-1) of the paper, so W_tau has the factor e(rank of tau), rank = dimension + 1; e 0 = 1 is a convention, e (D + 1) = 0 is e_D = 0. `Flg`: phi 1, ..., phi (D + 1) are tau_0, ..., tau_D. CONCLUSION: (1) there is such an e; (2) for EVERY list of regular functions with K e(r + 1) <= e(r) the statement holds. So this is more than the paper says, but the words "small function" of the paper mean the special form 1 / (C (1 + |y|^2)^N), and that form is not stated here: the e of (1) are the powers of 1 / K. `TopFam` with the vertices `Xv` (the x_a for marked a, and u_phi by Cramer's rule) and the forms `Wf` (the W_tau and the l_F): X'_y is a polytope with exactly these vertices and exactly these facet forms, regular in y, with the table `Tb` that does not depend on y, and (P1), (P2), (P3). The F are facets of X' with the same vertices (`Tb`). Then X' ⊆ X, and each marked face is a face of X' (the empty face included). The table gives also: at u_phi exactly the forms of phi are tight. The order of the proof is not that of the paper in (3) and (P2); see the hand proof. `prep_trunc` joins this with the preparation, so the hypotheses can be met.
* prep_hyp : The preparation gives the hypotheses of `trunc`
* prep_trunc : PREPARATION AND TRUNCATION: every family of (D + 1)-polytopes with one lattice and with pairwise disjoint marked facets has, after the preparation, the truncated family X' with the explicit forms and vertices, and it is a carrier
-/

/-! # Marked facet steps: truncation

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySimpa false

namespace PL.M6.Trunc

open PT4.Dm

open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty cover diamond rk_mono zero_span)

open PT4.Mk (Cov inter_face eq_of_rk coatom dec)

open PT4.Au (Fl Adj)

open PT4.Fac (fcv US Ed)

open PT4.Fp (Reg)

open PT4.Jc (Edg TopFam)

open PT4.Fa (Reg.dot Reg.inv Reg.iv Reg.one Reg.zero)

section graph

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ} {C : ℝ} {e : ℕ → ℝ}

variable (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v)

include P tb

/-- (P1) -/
theorem p1 (φ : Flg T Mk D) : Nat.card {ψ // Tb T Mk D ψ (.inr φ)} = D + 1 := by
  have : Function.Bijective fun i : Fin (D + 1) => (⟨nm φ (i.1 + 1) (by omega) (by omega), (tb_nm P tb φ φ (by omega) (by omega)).2 rfl⟩ : {ψ // Tb T Mk D ψ (.inr φ)}) := by
    constructor
    · intro i j h
      have h := congrArg Subtype.val h
      have h : φ.1 (i.1 + 1) = φ.1 (j.1 + 1) := congrArg Subtype.val (Sum.inl_injective h)
      have a := flg_rk P tb φ (show i.1 + 1 ≤ D + 2 by omega)
      rw [h, flg_rk P tb φ (by omega)] at a
      exact Fin.ext (by omega)
    · rintro ⟨ρ | f, h⟩
      · obtain ⟨i, i1, i2, q⟩ := h
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        exact ⟨⟨m, by omega⟩, Subtype.ext (congrArg Sum.inl (Subtype.ext q))⟩
      · exact h.elim
  rw [← Nat.card_eq_of_bijective _ this, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- (P2): the graph of the vertices u_φ is connected and has an edge -/
theorem p2 (B : Bd x l T Mk C) (E : Ep D (16 * (D + 2) * C ^ 4) e) (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) (hD : 2 ≤ D)
    {q q' : V} (n : q ≠ q') (hq : q ∉ mA T Mk) (hq' : q' ∉ mA T Mk) :
    (∀ g g', Relation.ReflTransGen (Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D)) g g') ∧ ∃ g g', Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D) g g' := by
  have P' := pol' P tb B E one dis hD ⟨q, hq⟩
  have S := sgn P tb B E one
  have con : ∀ g g', Relation.ReflTransGen (Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D)) g g' := fun g g' => by
    let mk : Option {f // f ∈ Mk} → Vx T Mk D → Prop := fun j i => match j with | none => False | some f => Tb T Mk D (.inr f) i
    have um : ∀ φ : Flg T Mk D, ¬ PT4.Noc.Mk1 mk (.inr φ) := by rintro φ ⟨j | j, h⟩ <;> exact h
    have im : ∀ a, PT4.Noc.Mk1 mk (.inl a) := by rintro ⟨a, f, hf, h⟩; exact ⟨some ⟨f, hf⟩, h⟩
    have := PT4.Dg.con_any (mk := mk) (q := fun j => match j with | none => al T l ∅ | some f => l f.1) (by omega) P' (fun ψ i => (S ψ i).2) (fun j i => by
      rcases j with _ | f
      · have := sg_v P tb B E i
        exact ⟨this.le, iff_of_false this.ne' not_false⟩
      · exact S (.inr f) i) (fun ψ => by
      rcases ψ with ⟨ρ, h, ne, nu, m⟩ | f
      · rcases one ρ h nu with o | ⟨f, hf, o⟩
        · refine ⟨none, ?_⟩
          rintro (_ | g) (a | φ) h1 h2
          · rfl
          · rfl
          · have : a.1 ∈ ρ ∩ mA T Mk := ⟨h1, a.2⟩
            rw [o] at this; exact this.elim
          · exact h2.elim
        · refine ⟨some ⟨f, hf⟩, ?_⟩
          rintro (_ | g) (a | φ) h1 h2
          · exact h2.elim
          · exact h2.elim
          · exact congrArg some (Subtype.ext (dis _ g.2 _ hf a.1 h2 (o ⟨h1, a.2⟩)))
          · exact h2.elim
      · refine ⟨some f, ?_⟩
        rintro (_ | g) (a | φ) h1 h2
        · exact h2.elim
        · exact h2.elim
        · exact congrArg some (Subtype.ext (dis _ g.2 _ f.2 a.1 h2 h1))
        · exact h2.elim) (um g) (um g')
    have key : ∀ i, Relation.ReflTransGen (US (Tb T Mk D) (PT4.Noc.Mk1 mk)) (.inr g) i → ∀ g', i = .inr g' → Relation.ReflTransGen (Edg (A := {v // v ∈ mA T Mk}) (G := Flg T Mk D) (Tb T Mk D)) g g' := fun i h => by
      induction h with
      | refl => intro g' q; rw [Sum.inr_injective q]
      | @tail b c h1 h2 ih =>
        rintro g' rfl
        rcases b with a | b
        · exact (h2.1 (im a)).elim
        · exact (ih b rfl).tail ⟨fun t => h2.2.2.1 (congrArg Sum.inr t), h2.2.2.2⟩
    exact key _ this g' rfl
  refine ⟨con, ?_⟩
  obtain ⟨φ, h1, -⟩ := flq P tb hq ((fa_vf P tb _).2 (v1 P tb q).1) rfl
  obtain ⟨φ', h2, -⟩ := flq P tb hq' ((fa_vf P tb _).2 (v1 P tb q').1) rfl
  exact PL.M6.Prep.edge_of (u := φ) (u' := φ') (fun t => n (by rw [t, h2] at h1; exact (Set.singleton_injective h1).symm)) (con φ φ')

end graph

/-- finitely many regular functions have one regular bound; it bounds the inverses of those that are positive everywhere -/
theorem bdd {s : Type} {E H : Finset (MvPolynomial s ℚ)} {I : Type} [Fintype I] (z : I → Basic E H → ℝ) (hz : ∀ i, Reg E H (z i)) : ∃ C : Basic E H → ℝ, Reg E H C ∧ ∀ y, 1 ≤ C y ∧ ∀ i, |z i y| ≤ C y ∧ ((∀ y', 0 < z i y') → 1 ≤ C y * z i y) := by
  classical
  let g : I → Basic E H → ℝ := fun i y => z i y * z i y + 1 + if ∀ y', 0 < z i y' then (z i y)⁻¹ else 0
  have g0 : ∀ i y, 0 ≤ g i y := fun i y => by
    show 0 ≤ z i y * z i y + 1 + if ∀ y', 0 < z i y' then (z i y)⁻¹ else 0
    split_ifs with h
    · have := inv_pos.2 (h y); nlinarith [mul_self_nonneg (z i y)]
    · nlinarith [mul_self_nonneg (z i y)]
  have gr : ∀ i, Reg E H (g i) := fun i => by
    by_cases h : ∀ y', 0 < z i y'
    · have : g i = fun y => z i y * z i y + 1 + (z i y)⁻¹ := funext fun y => by show _ + (if ∀ y', 0 < z i y' then _ else _) = _; rw [if_pos h]
      rw [this]
      exact (((hz i).mul (hz i)).add Reg.one).add (Reg.inv (hz i) fun y => (h y).ne')
    · have : g i = fun y => z i y * z i y + 1 + 0 := funext fun y => by show _ + (if ∀ y', 0 < z i y' then _ else _) = _; rw [if_neg h]
      rw [this]
      exact (((hz i).mul (hz i)).add Reg.one).add Reg.zero
  refine ⟨fun y => 1 + ∑ i, g i y, Reg.one.add (Reg.sum _ gr), fun y => ?_⟩
  have s0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => g0 i y
  refine ⟨by linarith, fun i => ?_⟩
  have le : g i y ≤ ∑ i, g i y := Finset.single_le_sum (fun i _ => g0 i y) (Finset.mem_univ i)
  constructor
  · have : |z i y| ≤ g i y := by
      show _ ≤ z i y * z i y + 1 + if ∀ y', 0 < z i y' then (z i y)⁻¹ else 0
      have a : |z i y| ≤ z i y * z i y + 1 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg (z i y), mul_self_nonneg (|z i y| - 1)]
      split_ifs with h
      · linarith [inv_pos.2 (h y)]
      · linarith
    linarith
  · intro h
    have p := h y
    have : (z i y)⁻¹ ≤ g i y := by
      show _ ≤ z i y * z i y + 1 + if ∀ y', 0 < z i y' then (z i y)⁻¹ else 0
      rw [if_pos h]; nlinarith [mul_self_nonneg (z i y)]
    calc (1 : ℝ) = (z i y)⁻¹ * z i y := (inv_mul_cancel₀ p.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p.le

section family

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : Basic E H → V → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}

theorem al_reg (lr : ∀ f a, Reg E H fun y => l y f a) (τ : Set V) (a : Fin (D + 2)) : Reg E H fun y => al T (l y) τ a := by
  classical
  have : (fun y => al T (l y) τ a) = fun y => ∑ f, if τ ⊆ Zf T f then l y f a else 0 := funext fun y => by
    unfold al; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun f _ => by split_ifs <;> rfl
  rw [this]
  exact Reg.sum _ fun f => by by_cases h : τ ⊆ Zf T f <;> simp only [h, if_true, if_false]; exacts [lr f a, Reg.zero]

theorem col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : (A *ᵥ Pi.single j 1) i = A i j := by simp

/-- the rank of a face does not depend on y -/
theorem rk_const (pol : ∀ y, Pol (x y) (l y)) (tab : ∀ y f v, l y f ⬝ᵥ x y v = 0 ↔ T f v) (y y' : Basic E H) {τ : Set V} (h : Fa T τ) : rk (x y) τ = rk (x y') τ := by
  obtain ⟨f, h1, h2, -⟩ := flag2 (pol y') ((fa_vf (pol y') (tab y') _).1 h) ((fa_vf (pol y') (tab y') _).1 h) subset_rfl
  have h3 := PT4.Dw.fl_tr (ru (pol y)) (fun Z => (fa_vf (pol y') (tab y') Z).symm.trans (fa_vf (pol y) (tab y) Z)) h1
  have r : rk (x y') τ ≤ D + 2 := (rk_mono (Set.subset_univ _)).trans (ru (pol y')).le
  have := h3.rk_eq (ru (pol y)) r
  rwa [h2] at this

/-- the marked faces stay faces of X' -/
theorem mk_face {τ : Set V} (h : Fa T τ) (hA : InA T Mk τ) (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) (nam : ∀ f, f ∉ Mk → Fa T (Zf T f) ∧ (Zf T f).Nonempty ∧ Zf T f ≠ Set.univ ∧ ¬ InA T Mk (Zf T f)) :
    Fa (Tb T Mk D) {i | ∃ a, i = .inl a ∧ a.1 ∈ τ} := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨F, hF, hA⟩ := hA
  refine ⟨{ψ | ψ = .inr ⟨F, hF⟩ ∨ (∃ g ∈ t, ∃ hg : g ∉ Mk, ψ = .inl ⟨_, nam g hg⟩) ∨ ∃ g ∈ t, ∃ hg : g ∈ Mk, ψ = .inr ⟨g, hg⟩}, ?_⟩
  ext i
  constructor
  · rintro ⟨a, rfl, ha⟩ ψ (rfl | ⟨g, gt, hg, rfl⟩ | ⟨g, gt, hg, rfl⟩)
    exacts [hA ha, ha g gt, ha g gt]
  · intro h
    rcases i with a | φ
    · refine ⟨a, rfl, fun g gt => ?_⟩
      by_cases hg : g ∈ Mk
      · exact h _ (.inr (.inr ⟨g, gt, hg, rfl⟩))
      · exact h _ (.inr (.inl ⟨g, gt, hg, rfl⟩))
    · exact (h _ (.inl rfl)).elim

/-- TRUNCATION AWAY FROM THE MARKED FACETS.
SOURCE. X_y, y in S, is a family of d-polytopes with one lattice, d = D + 1, D >= 3, prepared as in Step st:prep; 𝓕 is a set of pairwise disjoint facets, 𝒜 the set of the non-empty faces of the F in 𝓕, |𝒜| their union. l_G is the regular form of the facet G,
alpha_tau the sum of the l_G with G containing tau, tau_𝒜 = tau ∩ |𝒜|, W_tau = alpha_tau - e_(dim tau) alpha_(tau_𝒜) for the proper non-empty faces tau not in 𝒜, with e_D = 0, and X'_y = {all W_tau >= 0, l_F >= 0 (F in 𝓕)}. There are small functions e_0, ..., e_(D-1) of y such that X'_y ⊆ X_y is a d-polytope with a constant lattice; its vertices are
those in |𝒜| and one vertex u_phi for each complete flag phi = (tau_0 < ... < tau_D) of proper faces with tau_0 not in 𝒜; the F are facets of X'_y; and with V_0 = the set of the u_phi the family is a carrier, that is, (P1), (P2), (P3).
HAND PROOF. One polytope first; C >= 1 bounds the finitely many values below and the inverses of the positive ones, and 16 (D + 2) C^4 e_(i+1) <= e_i (with e_(-1) = 1). (a) For a flag, with tau_(-1) = the empty face, the D + 2 forms alpha_(tau_i), i = -1, ..., D, are independent: a vector on which the forms with i >= k are 0 is in the span of tau_k, by induction from
above. Let w_i be the dual basis. Then w_i is in the span of tau_(i+1). If rho is a face with tau_k in rho and tau_(k+1) not in rho, then alpha_rho(w_i) = 0 for i < k and alpha_rho(w_k) > 0, because the span of tau_k has codimension one in the span of tau_(k+1). (b) Let t_i = alpha_(tau_i)(u). The equations alpha_∅(u) = 1, W_(tau_i)(u) = 0 say t_(-1) = 1 and
t_i = e_i alpha_((tau_i)_𝒜)(u) with u = sum t_i w_i. For small e the sum of the |t_i| is at most 2 |t_(-1)|; so the system has one solution u_phi, given by Cramer's rule, and |t_i| <= 2 C e_i. The face (tau_i)_𝒜 does not contain tau_0, so t_i >= e_i / (2 C). (c) For a face rho outside the flag let k be the last index with tau_k in rho. Then dim rho > k and
2 C^2 alpha_rho(u) >= (3/4) e_k, and e_(dim rho) alpha_(rho_𝒜)(u) <= 2 C e_(k+1). So W_rho(u) > 0, and also l_F(u) > 0. (d) At a marked vertex a the form W_tau is 0 if a is in tau, and positive if not. (e) Chain: as in part (1) of the printed proof, two tight forms at a point outside |𝒜| belong to comparable faces. (f) X' ⊆ X because W_G = l_G for the
unmarked facets. The cone X' is the sum of its extreme rays. A point with l_F = 0 is a sum of vertices of F. At an extreme ray with all l_F > 0 at least D + 1 forms are tight; they are a chain, so they are a complete flag, and the ray is that of u_phi. (g) At u_phi, for each k there is a vertex with all forms of the flag tight but W_(tau_k): exchange tau_k (diamond property); if k = 0 and the new vertex
is marked, take this vertex. So each W_tau is the form of a facet, once for each tau. (h) (P1) is the table. (P2): (P3) as in the paper, with a face tau of
dimension less than D that contains a, not in 𝒜: the unmarked forms at a are zero, so W_tau = - e l_F, so l_F is zero too. (i) The family: the constant C is one regular function of y, 1 + the sum of z^2 + 1 and of 1 / z for the finitely many regular values z; so K = 16 (D + 2) C^4 is regular, and e_i = K^(-i-1) is a choice. The ranks of the faces do not depend on y.
FIDELITY. `Basic E H` is any basic set S over the rational numbers, with a point y0 (the paper: S closed). The polytopes are given as pointed cones in R^(D+2) by vertices x and facet forms l with one table T (`Pol`); `Reg` are the quotients of polynomials with rational coefficients without a zero of the denominator on S. `Mk` is 𝓕, `mA` is |𝒜|, `InA` says that a face is in 𝒜, `al` is alpha, `Fa` are the faces as sets of vertices (the
empty face and the polytope included). Hypotheses: `dis`, disjoint marked facets; `one`, (i) of Step st:prep; `two`, the edge in (ii) (the connectedness in (ii) is not needed). NUMBERING: e r here is e_(r-1) of the paper, so W_tau has the factor e(rank of tau), rank = dimension + 1; e 0 = 1 is a convention, e (D + 1) = 0 is e_D = 0. `Flg`: phi 1, ..., phi (D + 1) are tau_0, ..., tau_D.
CONCLUSION: (1) there is such an e; (2) for EVERY list of regular functions with K e(r + 1) <= e(r) the statement holds. So this is more than the paper says, but the words "small function" of the paper mean the special form 1 / (C (1 + |y|^2)^N), and that form is not stated here: the e of (1) are the powers of 1 / K. `TopFam` with the vertices `Xv` (the x_a for marked a, and u_phi by Cramer's rule) and the forms
`Wf` (the W_tau and the l_F): X'_y is a polytope with exactly these vertices and exactly these facet forms, regular in y, with the table `Tb` that does not depend on y, and (P1), (P2), (P3). The F are facets of X' with the same vertices (`Tb`). Then X' ⊆ X, and each marked face is a face of X' (the empty face included). The table gives also: at u_phi exactly the forms of phi are tight. The order of the proof is not that of the paper in (3) and (P2); see the hand proof.
`prep_trunc` joins this with the preparation, so the hypotheses can be met. -/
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
  have r0r : ∀ (φ : Flg T Mk D) i j, Reg E H fun y => R0 T (l y) φ.1 i j := fun φ i j => al_reg lr _ _
  have wr : ∀ (φ : Flg T Mk D) j a, Reg E H fun y => ww T (l y) φ.1 j a := fun φ j a => by
    unfold ww; simp only [col]
    exact Reg.iv (r0r φ) (fun y => det0 (pol y) (tab y) (flg_fl (pol y) (tab y) φ)) a j
  obtain ⟨C, Cr, hC⟩ := bdd (E := E) (H := H) (I := (Set V × V) ⊕ (Flg T Mk D × Set V × Fin (D + 2))) (fun i y => match i with | .inl (ρ, v) => al T (l y) ρ ⬝ᵥ x y v | .inr (φ, ρ, j) => al T (l y) ρ ⬝ᵥ ww T (l y) φ.1 j) (by
    rintro (⟨ρ, v⟩ | ⟨φ, ρ, j⟩)
    · exact Reg.dot (al_reg lr ρ) (xr v)
    · exact Reg.dot (al_reg lr ρ) (wr φ j))
  have B : ∀ y, Bd (x y) (l y) T Mk (C y) := fun y => by
    refine ⟨(hC y).1, fun ρ v => (le_abs_self _).trans ((hC y).2 (.inl (ρ, v))).1, fun ρ v h hv => ((hC y).2 (.inl (ρ, v))).2 fun y' => al_pos (pol y') (tab y') h hv, fun φ ρ j => ((hC y).2 (.inr (φ, ρ, j))).1, fun φ ρ h k hk h1 h2 => ?_⟩
    exact ((hC y).2 (.inr (φ, ρ, ⟨k, hk⟩))).2 fun y' => ww_pos (pol y') (tab y') (flg_fl (pol y') (tab y') φ) h hk h1 h2
  let K : Basic E H → ℝ := fun y => 16 * (D + 2) * C y ^ 4
  have Kr : Reg E H K := by
    have c1 : Reg E H fun _ => (16 * ((D : ℝ) + 2)) := by have := Reg.const (E := E) (H := H) (16 * ((D : ℚ) + 2)); push_cast at this; exact this
    have : K = fun y => 16 * ((D : ℝ) + 2) * (C y * C y * (C y * C y)) := funext fun y => by show _ * C y ^ 4 = _; ring
    rw [this]
    exact c1.mul ((Cr.mul Cr).mul (Cr.mul Cr))
  have K1 : ∀ y, 1 ≤ K y := fun y => (kk (B y)).2.2.2.2
  refine ⟨K, Kr, K1, ⟨fun r y => if r ≤ D then (K y)⁻¹ ^ r else 0, fun r => ?_, fun y => ?_⟩, fun e er Ee => ⟨?_, fun y z h f => sub (pol y) (tab y) (Ee y) one dis h f, fun τ h hA => mk_face h hA dis fun f hf => fnm (pol y0) (tab y0) one dis hf⟩⟩
  · by_cases h : r ≤ D
    · simp only [if_pos h]
      have Ki : Reg E H fun y => (K y)⁻¹ := Reg.inv Kr fun y => (lt_of_lt_of_le one_pos (K1 y)).ne'
      clear h
      induction r with
      | zero => simpa only [pow_zero] using (Reg.one : Reg E H fun _ => (1 : ℝ))
      | succ r ih => simp only [pow_succ]; exact ih.mul Ki
    · simp only [if_neg h]; exact Reg.zero
  · have k0 : 0 < K y := lt_of_lt_of_le one_pos (K1 y)
    refine ⟨by simp, by simp, fun r h => by simp only [if_pos h]; positivity, fun r h => ?_⟩
    by_cases h' : r + 1 ≤ D
    · simp only [if_pos h, if_pos h']
      rw [pow_succ, mul_left_comm, mul_inv_cancel₀ k0.ne', mul_one]
    · simp only [if_pos h, if_neg h', mul_zero]; positivity
  · refine ⟨fun y => pol' (pol y) (tab y) (B y) (Ee y) one dis hD2 ⟨q, hq⟩, fun y ψ i => (sgn (pol y) (tab y) (B y) (Ee y) one ψ i).2, ?_, ?_, p1 (pol y0) (tab y0), p2 (pol y0) (tab y0) (B y0) (Ee y0) one dis hD2 hqq.1 hq hq', fun y a z h => p3 (pol y) (tab y) (Ee y) one dis hD2 a z h⟩
    · rintro (v | φ) a
      · exact xr v.1 a
      · show Reg E H fun y => uu T Mk (l y) (fun r => e r y) φ.1 a
        unfold uu; simp only [col]
        refine Reg.iv (fun i j => ?_) (fun y => det1 (pol y) (tab y) (B y) (Ee y) φ) a 0
        show Reg E H fun y => al T (l y) (φ.1 i.1) j - (if i.1 = 0 then 0 else e i.1 y) * al T (l y) (φ.1 i.1 ∩ mA T Mk) j
        refine (al_reg lr _ _).sub (Reg.mul ?_ (al_reg lr _ _))
        by_cases h : i.1 = 0 <;> simp only [h, if_true, if_false]
        exacts [Reg.zero, er _]
    · rintro (ρ | f) a
      · have : (fun y => Wf T Mk (l y) (rk (x y)) (fun r => e r y) (.inl ρ) a) = fun y => al T (l y) ρ.1 a - e (rk (x y0) ρ.1) y * al T (l y) (ρ.1 ∩ mA T Mk) a := funext fun y => by
          rw [← rk_const pol tab y y0 ρ.2.1]; rfl
        rw [this]
        exact (al_reg lr _ _).sub ((er _).mul (al_reg lr _ _))
      · exact lr f.1 a

/-- the preparation gives the hypotheses of `trunc` -/
theorem prep_hyp {A : Type} {w : Basic E H → A → Fin (D + 1) → ℝ} {Nk : Set (Set A)} {i : A → V} (dis : ∀ F ∈ Nk, ∀ F' ∈ Nk, ∀ a ∈ F, a ∈ F' → F = F') (R : PL.M6.Prep.Prepared w Nk x l T i) (y0 : Basic E H) :
    let Mk : Set Φ := {f | ∃ F ∈ Nk, ∀ u, T f u ↔ u ∈ i '' F}
    (mA T Mk = i '' ⋃₀ Nk) ∧ (∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) ∧ (∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) ∧ ∃ q q', q ∉ mA T Mk ∧ q' ∉ mA T Mk ∧ Ed T q q' := by
  intro Mk
  have m : mA T Mk = i '' ⋃₀ Nk := by
    ext u; constructor
    · rintro ⟨f, ⟨F, hF, h⟩, hu⟩
      obtain ⟨a, ha, rfl⟩ := (h u).1 hu
      exact ⟨a, ⟨F, hF, ha⟩, rfl⟩
    · rintro ⟨a, ⟨F, hF, ha⟩, rfl⟩
      obtain ⟨f, h⟩ := R.fac F hF
      exact ⟨f, ⟨F, hF, h⟩, (h _).2 ⟨a, ha, rfl⟩⟩
  refine ⟨m, ?_, fun τ h n => ?_, ?_⟩
  · rintro f ⟨F, hF, h⟩ g ⟨F', hF', h'⟩ v hv hv'
    obtain ⟨a, ha, rfl⟩ := (h v).1 hv
    obtain ⟨b, hb, q⟩ := (h' _).1 hv'
    rw [R.inj q] at hb
    have := dis F hF F' hF' a ha hb
    subst this
    exact fac_le (R.pol y0) (R.tab y0) fun v hv => (h v).2 ((h' v).1 hv)
  · rw [m]
    obtain ⟨t, rfl⟩ := h
    have pf : PL.M6.Prep.PFace T {v | ∀ f ∈ t, T f v} := ⟨t, Set.nonempty_iff_ne_empty.2 fun q => n (by rw [q]; simp), fun u => Iff.rfl⟩
    rcases R.one _ pf with q | ⟨F, hF, q, -⟩
    · exact .inl q
    · obtain ⟨f, h⟩ := R.fac F hF
      exact .inr ⟨f, ⟨F, hF, h⟩, q.trans fun u hu => (h u).2 hu⟩
  · rw [m]; exact R.edge

/-- PREPARATION AND TRUNCATION: every family of (D + 1)-polytopes with one lattice and with pairwise disjoint marked facets has, after the preparation, the truncated family X' with the explicit forms and vertices, and it is a carrier -/
theorem prep_trunc (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) {A : Type} [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ) (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Nk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Nk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Nk, ∀ F' ∈ Nk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U) (Mk : Set W) (e : ℕ → Basic E H → ℝ),
      PL.M6.Prep.Prepared w Nk x l Z i ∧ mA Z Mk = i '' ⋃₀ Nk ∧ (∀ r, Reg E H (e r)) ∧ (∀ y, Ep D 1 fun r => e r y) ∧
      TopFam E H (fun y => Xv (D := D) (x y) (l y) Z Mk fun r => e r y) (fun y => Wf Z Mk (l y) (rk (x y)) fun r => e r y) (Tb Z Mk D) := by
  obtain ⟨y0, hy0⟩ := ne
  obtain ⟨U, W, _, _, x, l, Z, i, R⟩ := PL.M6.Prep.prep D hD s E H ⟨y0, hy0⟩ A w wr hw wc Nk mk dis
  obtain ⟨h1, h2, h3, h4⟩ := prep_hyp dis R ⟨y0, hy0⟩
  obtain ⟨K, -, K1, ⟨e, er, Ee⟩, k⟩ := trunc hD R.pol R.tab R.xr R.lr ⟨y0, hy0⟩ h2 h3 h4
  refine ⟨U, W, inferInstance, inferInstance, x, l, Z, i, _, e, R, h1, er, fun y => ⟨(Ee y).z, (Ee y).t, (Ee y).p, fun r hr => ?_⟩, (k e er Ee).1⟩
  exact (mul_le_mul_of_nonneg_right (K1 y) ((Ee y).nn (by omega))).trans ((Ee y).s r hr)

end family

end PL.M6.Trunc
