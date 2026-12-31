/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CutShape

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
served. σ_v(y) has regular coefficients and is nearer to σ_v^0 than the number ε_v of this good star. The matrix of the coordinates and its inverse are regular in y, so hosts for σ_v(y) go to hosts for (h_v; I_v).

one_lattice. A form q_k of R_v that is ≥ 0 on P_v is positive at each point with h_v > 0 and p ≥ 0 for p in I_v: else its zeros on R_v would be in P_v or on a facet p = 0, against the uniqueness of facet forms. So the set of all points with p ≥ 0 for the forms of K_y but the h_v and with all q_k ≥ 0 is the union: if all h_v ≥ 0 the point is in K_y, else it is in one U_v, and in R_v. The points of K_y are combinations of the (f_i, 0) and of points of the P_v, and these are combinations of vertices of the R_v. The table of zeros is read off st:K (c) and (H1), (H2). Each listed form but the bottom is a facet form of some R_v, and its zeros there span its hyperplane.

ev1. The facets q_k of R_v keep their vertices, so the lock (H3) gives y_v and Ψ_v. The vertices of R_v on p = 0 span this hyperplane, and M_p ∘ Ψ_v is 0 there and positive at the other vertices.

ev2. At an edge {v, v'} the map Ψ_v'^(-1) Ψ_v takes the common forms at y_v to positive multiples of those at y_v'. By st:frame the numbers η_r, so u(y), and then y, agree, and the map is a positive multiple of the identity. The graph Γ_0 is connected.

ev3. For the vertices of the R_v this is st:ev1 and st:ev2. The vector w_i of the name (f_i, 0) is a common zero of the M_p with (f_i, 0) on p = 0, so Ψ^(-1) w_i is a common zero of these p at y, and by st:p3 it is a multiple of (f_i(y), 0). The factor is positive, because the form of a cut E^r_l, which is in some I_v, is positive at both vectors.

gluing_exists. Take β, ω, then rational vectors with a good star at every vertex (`good_vectors`), then κ_0 (`kap_ex`) and a rational κ < κ_0 with 8κ < ε_v for all v, then the small function ε(y) (`small_eps`), then the hosts (`served`).

Definitions. `Gluing`: The data of the construction for all y: tables of X_y, the slope forms, a small ε(y), hosts R_v(y) with (H1), (H2) and the lock (H3). `InK`: The cone of K_y. `InR`: The cone of the host R_v(y). `JAt`: The claims of st:J at one point y; the table of zeros is `Tb (rrR C) (zfR C) Z`, in which no y occurs.

=== STATEMENTS
* edge_zero : The forms of an edge, 1 and θ_l have no common zero
* geo : The cut cones satisfy the hypotheses of the library theorem on glueing
* every : st:ev1 - st:ev3 together: every realization w of the type P is equivalent to J_y for one y in S
* gluing_exists : THE CONSTRUCTION EXISTS, so the hypotheses of `one_lattice`, `ev1`, `ev2`, `ev3` can be met, for each N. Note: l is a number between 1/β and all entries of the a^r; ω > dβ + 1 is the paper's bound, d = D + 1.
-/

/-! # Marked facet steps: glued lattice

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PLM3

open PT4.Dm PT4.Dm.Ct PT4.Fdm PT4.Fp

open PT4.Pa (iv iv_mul mul_iv)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv reg_rq rq_rat RQ)

open PT4.Du (Eqv)

variable {μ : Type} [Fintype μ]

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}

section one

variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {th : L → EV (D + 2)}

/-- the forms of an edge, 1 and θ_l have no common zero -/
theorem edge_zero (R : Rlz C H ph s u f) (t0 : ∀ l, th l ⬝ᵥ u (C.e0 l) = 0) (t1 : ∀ l, th l ⬝ᵥ u (C.e1 l) = 1) (l : L) {z : EV (D + 2)} (h1 : ∀ i, H (C.tri l i) ⬝ᵥ z = 0) (h2 : s ⬝ᵥ z = 0) (h3 : th l ⬝ᵥ z = 0) : z = 0 := by
  classical
  obtain ⟨a, ha⟩ := C.at0 l
  obtain ⟨a', ha'⟩ := C.at1 l
  have F : EdgeForms (fun i => H (C.tri l i)) s (th l) (u (C.e0 l)) (u (C.e1 l)) :=
    ⟨fun d hd => R.ind l d fun y => by
        have := congrArg (· ⬝ᵥ y) hd
        simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] using this,
      fun i => (R.un _ _).2.2 ⟨C.q _ a i, by rw [C.qt, ha]⟩, fun i => (R.un _ _).2.2 ⟨C.q _ a' i, by rw [C.qt, ha']⟩, R.us _, R.us _, t0 l, t1 l⟩
  by_contra z0
  let g : Option (Option (Fin D)) → EV (D + 2) := fun o => o.elim s fun o => o.elim (th l) fun i => H (C.tri l i)
  have li : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_option, Fintype.sum_option] at hc
    obtain ⟨h1, h2, h3⟩ := F.li (d := fun i => c (some (some i))) (x := c none) (y := c (some none)) (by
      rw [← hc]; show _ = c none • s + (c (some none) • th l + ∑ i, c (some (some i)) • H (C.tri l i)); abel)
    rintro (_ | _ | i)
    exacts [h2, h3, congrFun h1 i]
  have := (card_zero li z0 (by rintro (_ | _ | i); exacts [h2, h3, h1 i])).1
  simp at this

end one

section fam

variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {Hy : Basic E0 H0 → N → EV (D + 2)} {phy sy : Basic E0 H0 → EV (D + 2)} {uy : Basic E0 H0 → G → EV (D + 2)} {fy : Basic E0 H0 → B → EV (D + 2)} {ty : Basic E0 H0 → L → EV (D + 2)} {wy : Basic E0 H0 → μ → ℝ}

variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} {ε : Basic E0 H0 → ℝ} {κ ω β lam : ℝ}

/-- the cut cones satisfy the hypotheses of the library theorem on glueing -/
theorem geo [Nonempty G] (hD : 0 < D) (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y)) (t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0) (t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1)
    (P : ∀ y, CutAt C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) ω β lam) (k0 : 0 < κ) (dt : ∀ l i, T l (.inl 0) i - 2 * T l (.inl 1) i + T l (.inl 2) i ≠ 0) (wi : Function.Injective wy) :
    Geo (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) (fun y => cap C (Hy y) (sy y) ω (ε y)) fy (rrR C) (.inl none) (zfR C) (adj C) where
  ln j := ⟨sy j, fun y y0 hy => (R j).s_pos (fun n => hy (.inl (some n))) (hy (.inl none)) y0⟩
  cov := by
    rintro ((_ | n) | ⟨l, r⟩) hp
    · exact absurd rfl hp
    · obtain ⟨v, m, rfl⟩ := C.cov n; exact ⟨v, .inl m, rfl⟩
    · obtain ⟨a, ha⟩ := C.at0 l; exact ⟨C.e0 l, .inr (a, r), by simp only [rrR, ha]⟩
  unc := by rintro v (m | ⟨a, r⟩) <;> simp [rrR]
  k1 j y h1 h2 := gen (R j) (P j) y h1 h2
  far j v y y0 h1 h2 := (far (P j) v y y0 h1 h2).2
  fn j p b := fzr (R j) (P j) p b
  fh j v b := fhp (R j) (P j) v b
  f0 b := by obtain ⟨v⟩ := ‹Nonempty G›; exact ⟨v, .inr (⟨0, hD⟩, .inl 0), id⟩
  fk j b y hy := (R j).fk b y fun n hn => by obtain ⟨v, m, rfl⟩ := C.cov n; exact hy v (.inl m) hn
  fi b b' h := C.fi b b' fun n hn => h (.inl (some n)) hn
  z0 b := trivial
  k0 j y hy := (R j).k0 y hy
  frame := by
    intro v v' hv j j' Θ hΘ
    obtain ⟨l, hl⟩ := hv
    have com : ∀ p, (∃ i, rrR C (C.e0 l) i = p) → (∃ i, rrR C (C.e1 l) i = p) → ∃ d : ℝ, 0 < d ∧ ∀ y, KF C T (Hy j') (phy j') (sy j') (ty j') (ε j') κ (wy j') p ⬝ᵥ Θ y = d * (KF C T (Hy j) (phy j) (sy j) (ty j) (ε j) κ (wy j) p ⬝ᵥ y) := by
      rintro p ⟨i, h1⟩ ⟨i', h2⟩
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := hΘ i i' (h1.trans h2.symm); rwa [h1] at this
      · have := hΘ i' i (h2.trans h1.symm); rwa [h2] at this
    obtain ⟨a, ha⟩ := C.at0 l
    obtain ⟨a', ha'⟩ := C.at1 l
    have tz : ∀ i, Hy j (C.tri l i) ⬝ᵥ uy j (C.e0 l) = 0 := fun i => ((R j).un _ _).2.2 ⟨C.q _ a i, by rw [C.qt, ha]⟩
    have tw : ∀ i, Hy j (C.tri l i) ⬝ᵥ uy j (C.e1 l) = 0 := fun i => ((R j).un _ _).2.2 ⟨C.q _ a' i, by rw [C.qt, ha']⟩
    obtain ⟨h1, h2⟩ := frameR (dt l) (P j).e0 (P j').e0 k0 k0 (q := fun m => 3 + (wy j m + 1) / 2) (q' := fun m => 3 + (wy j' m + 1) / 2) (H := fun i => Hy j (C.tri l i)) (H' := fun i => Hy j' (C.tri l i)) (S := sy j) (S' := sy j') (t := ty j l) (t' := ty j' l)
      tz tw ((R j).us _) ((R j).us _) (t0 j l) (t1 j l) ((R j).ind l) Θ
      (fun i => com (.inl (some (C.tri l i))) ⟨.inl (C.q (C.e0 l) a i), by simp only [rrR, C.qt, ha]⟩ ⟨.inl (C.q (C.e1 l) a' i), by simp only [rrR, C.qt, ha']⟩)
      (fun r => com (.inr (l, r)) ⟨.inr (a, r), by simp only [rrR, ha]⟩ ⟨.inr (a', r), by simp only [rrR, ha']⟩)
    obtain rfl := wi (funext fun m => by have := congrFun h1 m; linarith : wy j = wy j')
    obtain ⟨m, m0, h2⟩ := h2 rfl rfl
    refine ⟨rfl, m, m0, fun y => sub_eq_zero.1 ?_⟩
    refine edge_zero (R j) (t0 j) (t1 j) l (fun i => ?_) ?_ ?_ <;> rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    · rw [h2.1, sub_self]
    · rw [h2.2.1, sub_self]
    · rw [h2.2.2, sub_self]
  con := C.con
  edge := by obtain ⟨v⟩ := ‹Nonempty G›; exact ⟨C.e0 (C.ed v ⟨0, hD⟩), C.e1 (C.ed v ⟨0, hD⟩), _, .inl ⟨rfl, rfl⟩⟩

theorem eta_reg (wr : ∀ m, Reg E0 H0 fun y => wy y m) (r : Fin 3 ⊕ μ) : Reg E0 H0 fun y => eta (wy y) r := by
  rcases r with i | m
  · fin_cases i
    · exact Reg.zero
    · exact Reg.one
    · have := Reg.const (E := E0) (H := H0) 2; exact_mod_cast this
  · have h3 : Reg E0 H0 fun _ => (3 : ℝ) := by have := Reg.const (E := E0) (H := H0) 3; exact_mod_cast this
    have h2 : Reg E0 H0 fun _ => (2 : ℝ)⁻¹ := by have := Reg.const (E := E0) (H := H0) (2⁻¹ : ℚ); push_cast at this; exact this
    have : (fun y => eta (wy y) (.inr m)) = fun y => 3 + (wy y m + 1) * (2 : ℝ)⁻¹ := by funext y; show 3 + (wy y m + 1) / 2 = _; ring
    rw [this]; exact h3.add (((wr m).add Reg.one).mul h2)

/-- SOURCE. "By (d) the regular family σ_v(y), y in S, is served. We take N ... and get hosts R_v(y) in the coordinates (z_H, 1). We carry them to E by the coordinates (eq:star) of the point y, which are regular in y."
HAND PROOF. σ_v(y) has regular coefficients and is nearer to σ_v^0 than the number ε_v of this good star. The matrix of the coordinates and its inverse are regular in y, so hosts for σ_v(y) go to hosts for (h_v; I_v).
FIDELITY. Same claim; κ, ω and the vectors are rational. -/
theorem served (hne : (Basic E0 H0).Nonempty) (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y)) (Hr : ∀ n a, Reg E0 H0 fun y => Hy y n a) (sr : ∀ a, Reg E0 H0 fun y => sy y a) (tr : ∀ l a, Reg E0 H0 fun y => ty y l a) (wr : ∀ m, Reg E0 H0 fun y => wy y m)
    (t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0) (t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1) (hw' : ∀ y m, |wy y m| ≤ 1) (er : Reg E0 H0 ε) (e0 : ∀ y, 0 < ε y) {T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ} {κ' ω' : ℚ} (k0 : 0 < κ')
    (kb : ∀ y v l, ε y * Kb C (Hy y) (sy y) v (ty y l) ≤ 1) {εv : ℝ} (hε : 4 * (κ' : ℝ) < εv) (v : G) (HG : GoodWith εv (hw D ω') (LSR (C.q v) fun a r i => (T' (C.ed v a) r i : ℝ))) (M : ℕ) :
    FServedR E0 H0 M (fun y => cap C (Hy y) (sy y) ω' (ε y) v) fun y i => KF C (fun l r i => (T' l r i : ℝ)) (Hy y) (phy y) (sy y) (ty y) (ε y) κ' (wy y) (rrR C v i) := by
  classical
  have k0' : (0 : ℝ) < κ' := by exact_mod_cast k0
  obtain ⟨-, ε0, HG⟩ := HG
  have sgq : ∀ (i m : Fin (D + 2)), (Pi.single i 1 : EV (D + 2)) m ∈ RQ := fun i m => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have hs := HG σ E0 H0 hne M (fun _ => hw D ω') (fun y => sg C (fun l r i => (T' l r i : ℝ)) (Hy y) (sy y) (ty y) (ε y) κ' (wy y) v) (fun a => reg_rq (by
      refine Fin.lastCases ?_ (fun m => ?_) a
      · rw [hw_l]; exact neg_mem (rq_rat _)
      · rw [hw_c]; exact one_mem _)) (by
    rintro (m | ⟨a, r⟩) i
    · exact reg_rq (sgq _ _)
    · refine Reg.sub (reg_rq ?_) (((Reg.const κ').mul (eta_reg wr r)).mul ?_)
      · simp only [LSR, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_mem (sum_mem fun i _ => mul_mem (rq_rat _) (sgq _ _)) (sgq _ _)
      · refine Fin.lastCases ?_ (fun m => ?_) i
        · simp only [thc, Fin.lastCases_last]; exact mu_reg R Hr sr tr v _ _
        · simp only [thc, Fin.lastCases_castSucc]; exact er.mul (mu_reg R Hr sr tr v _ _)) (fun j a => by rw [sub_self, abs_zero]; exact ε0)
    fun y i j => (sg_near (R y) (t0 y) (t1 y) (hw' y) (e0 y) k0' v (kb y v) i j).trans_lt hε
  exact hs.gl (M := fun y => Md C (Hy y) (sy y) v (ε y)) (fun y => (R y).Md_det v (e0 y).ne') (fun i j => Md_reg Hr sr er e0 v i j) ε (fun y _ => ε y) e0 (fun y _ => e0 y) (fun y z => hw_Md (R y) (e0 y) v z) fun y i z => sg_dot (R y) (e0 y) v i z

variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)] {xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)} {sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)} {Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop}

/-- the data of the construction for all y: tables of X_y, the slope forms, a small ε(y), hosts R_v(y) with (H1), (H2) and the lock (H3) -/
structure Gluing (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → N → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (uy : Basic E0 H0 → G → EV (D + 2)) (fy : Basic E0 H0 → B → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2)) (ε : Basic E0 H0 → ℝ) (κ ω β lam : ℝ) (wy : Basic E0 H0 → μ → ℝ)
    (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)) (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop) : Prop where
  R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y)
  t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0
  t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1
  P : ∀ y, CutAt C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) ω β lam
  k0 : 0 < κ
  dt : ∀ l i, T l (.inl 0) i - 2 * T l (.inl 1) i + T l (.inl 2) i ≠ 0
  wi : Function.Injective wy
  st : ∀ y v, Star (cap C (Hy y) (sy y) ω (ε y) v) fun i => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i)
  HH : Hst (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) (fun y => cap C (Hy y) (sy y) ω (ε y)) (rrR C) xh sh Z
  lock : ∀ v (w : U v → EV (D + 2)) (t : S v → EV (D + 2)), (∀ k a, 0 ≤ t k ⬝ᵥ w a ∧ (t k ⬝ᵥ w a = 0 ↔ Z v (.inr k) a)) →
    ∃ (y : Basic E0 H0) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), ∀ a, 0 < c a ∧ w a = c a • Ψ (xh v y a)

/-- the cone of K_y -/
def InK (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → N → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2)) (ε : Basic E0 H0 → ℝ) (κ ω : ℝ) (wy : Basic E0 H0 → μ → ℝ) (y : Basic E0 H0) (z : EV (D + 2)) : Prop :=
  ∀ o, 0 ≤ KA C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) ω o ⬝ᵥ z

/-- the cone of the host R_v(y) -/
def InR (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → N → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2)) (ε : Basic E0 H0 → ℝ) (κ ω : ℝ) (wy : Basic E0 H0 → μ → ℝ) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)) (y : Basic E0 H0) (v : G) (z : EV (D + 2)) : Prop :=
  InU C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) ω v z ∧ ∀ k, 0 ≤ sh v y k ⬝ᵥ z

/-- the claims of st:J at one point y; the table of zeros is `Tb (rrR C) (zfR C) Z`, in which no y occurs -/
structure JAt (C : Comb D G N L B) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (Hy : Basic E0 H0 → N → EV (D + 2)) (phy sy : Basic E0 H0 → EV (D + 2)) (fy : Basic E0 H0 → B → EV (D + 2)) (ty : Basic E0 H0 → L → EV (D + 2)) (ε : Basic E0 H0 → ℝ) (κ ω : ℝ) (wy : Basic E0 H0 → μ → ℝ)
    (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)) (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop) (y : Basic E0 H0) : Prop where
  /-- J_y is a d-polytope with these vertices and these facets, each once -/
  pol : Pol (XV fy xh y) (HF (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) sh y)
  /-- J_y is the union of K_y and the hosts -/
  uni : ∀ z, (∀ F, 0 ≤ HF (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) sh y F ⬝ᵥ z) ↔ InK C T Hy phy sy ty ε κ ω wy y z ∨ ∃ v, InR C T Hy phy sy ty ε κ ω wy sh y v z
  /-- which vertex lies on which facet -/
  tab : ∀ F V, HF (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) sh y F ⬝ᵥ XV fy xh y V = 0 ↔ Tb (rrR C) (zfR C) Z F V
  /-- R_v(y) ∩ {h_v = 0} = P_v -/
  pv : ∀ v z, (InR C T Hy phy sy ty ε κ ω wy sh y v z ∧ cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ z = 0) ↔ cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ z = 0 ∧ ∀ i, 0 ≤ KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z
  /-- each vertex of K_y that is not a (f_i, 0), that is, each vertex of a P_v, is a vertex of R_v(y): so the vertices of J_y are those of K_y and those of the hosts -/
  kvx : ∀ (v : G) (W : Finset (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ))) (z : EV (D + 2)), W.card = D → z ≠ 0 → cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ z = 0 → (∀ i, 0 ≤ KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z) → (∀ i, KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z = 0 ↔ i ∈ W) →
    ∃ a, ∃ c : ℝ, 0 < c ∧ z = c • xh v y a
  /-- the facet q_k = 0 of J_y has only vertices of R_v(y) -/
  hid : ∀ v k V, HF (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) sh y (.inr ⟨v, k⟩) ⬝ᵥ XV fy xh y V = 0 → ∃ a, V = .inr ⟨v, a⟩ ∧ Z v (.inr k) a

variable [Nonempty G]

theorem Gluing.geo (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) :
    Geo (fun y => KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y)) (fun y => cap C (Hy y) (sy y) ω (ε y)) fy (rrR C) (.inl none) (zfR C) (adj C) := PLM3.geo hD Q.R Q.t0 Q.t1 Q.P Q.k0 Q.dt Q.wi

/-- SOURCE. st:J: J_y = K_y ∪ ⋃ R_v(y) is a d-polytope; its vertices are the vertices of K_y and those of all R_v(y); its facets are the bottom, one facet M_p for each p in ⋃ I_v, and the facets q_k = 0 of all R_v(y); M_p contains the vertices of K_y on p = 0 and the vertices on p = 0 of all R_v(y) with p in I_v; the facet q_k = 0 of R_v(y) keeps its vertices; the face lattice does not depend on y.
HAND PROOF. A form q_k of R_v that is ≥ 0 on P_v is positive at each point with h_v > 0 and p ≥ 0 for p in I_v: else its zeros on R_v would be in P_v or on a facet p = 0, against the uniqueness of facet forms. So the set of all points with p ≥ 0 for the forms of K_y but the h_v and with all q_k ≥ 0 is the union: if all h_v ≥ 0 the point is in K_y, else it is in one U_v, and in R_v.
The points of K_y are combinations of the (f_i, 0) and of points of the P_v, and these are combinations of vertices of the R_v. The table of zeros is read off st:K (c) and (H1), (H2). Each listed form but the bottom is a facet form of some R_v, and its zeros there span its hyperplane.
FIDELITY. All claims are on the cones in E. The facet M_p has the name `.inl p`, the facet q_k = 0 of R_v the name `.inr ⟨v, k⟩`. The rows of `Tb`: (f_i, 0) lies on M_p iff `zfR C p i`; the vertex a of R_v lies on M_p iff p is the name of some i in I_v and a lies on the facet p_i = 0 of R_v. Equal tables give equal face lattices. D ≥ 1 is enough here. -/
theorem one_lattice (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (y : Basic E0 H0) : JAt C T Hy phy sy fy ty ε κ ω wy xh sh Z y := by
  classical
  have GG := Q.geo hD
  have HH := Q.HH
  have tb := HF_tab HH GG y
  have fr := fun v z (z0 : z ≠ 0) h1 h2 => far (Q.P y) v z z0 h1 h2
  refine ⟨glue_pol HH GG y, fun z => ⟨fun h => ?_, ?_⟩, tb, fun v z => ⟨fun h => ⟨h.2, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.le, h.2⟩, HH.phi v y z h.1 h.2⟩, h.1⟩⟩, fun v W z cW z0 h1 h2 h3 => ?_, fun v k V h => ?_⟩
  · by_cases k : ∀ v, 0 ≤ cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ z
    · left; rintro (p | v); exacts [h (.inl p), k v]
    · right; push Not at k; obtain ⟨v, hv⟩ := k
      exact ⟨v, ⟨hv.le, fun i => h (.inl _)⟩, fun k => h (.inr ⟨v, k⟩)⟩
  · by_cases z0 : z = 0
    · intro _ F; rw [z0, dotProduct_zero]
    rintro (h | ⟨v, ⟨h1, h2⟩, h3⟩)
    · rintro (p | ⟨v, k⟩)
      · exact h (.inl p)
      · rcases (h (.inr v)).lt_or_eq with q | q
        · exact (out HH v y k (fun p => h (.inl p)) q).le
        · exact HH.phi v y z q.symm (fun i => h (.inl _)) k
    · obtain ⟨-, a1, a2⟩ := fr v z z0 h1 h2
      have a3 : ∀ p, 0 ≤ KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) p ⬝ᵥ z := fun p => by
        by_cases k : ∃ i, rrR C v i = p
        · obtain ⟨i, rfl⟩ := k; exact h2 i
        · push Not at k; exact (a1 p k).le
      rintro (p | ⟨v', k⟩)
      · exact a3 p
      · by_cases e : v' = v
        · subst e; exact h3 k
        · exact (out HH v' y k a3 (a2 v' e)).le
  · obtain ⟨c, c0, hc⟩ := (HH.pol v y).comp z (by
      rintro ((_ | i) | k)
      · show 0 ≤ (-cap C (Hy y) (sy y) ω (ε y) v) ⬝ᵥ z; rw [neg_dotProduct, h1, neg_zero]
      · exact h2 i
      · exact HH.phi v y z h1 h2 k)
    obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
      by_contra k; push Not at k; exact z0 (by rw [hc]; exact Finset.sum_eq_zero fun a _ => by rw [k a, zero_smul])
    have van : ∀ g : EV (D + 2), (∀ a, 0 ≤ g ⬝ᵥ xh v y a) → g ⬝ᵥ z = 0 → g ⬝ᵥ xh v y a = 0 := fun g hg h => by
      rw [hc, dotProduct_sum] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 a) (hg a)).1 h a (Finset.mem_univ a)
      rw [dotProduct_smul, smul_eq_mul] at this; exact (mul_eq_zero.1 this).resolve_left ha
    have b1 : cap C (Hy y) (sy y) ω (ε y) v ⬝ᵥ xh v y a = 0 := by
      have := van (-cap C (Hy y) (sy y) ω (ε y) v) (fun a => (HH.pol v y).nn (.inl none) a) (by rw [neg_dotProduct, h1, neg_zero])
      rwa [neg_dotProduct, neg_eq_zero] at this
    obtain ⟨d, hd⟩ := star_line (Q.st y v) (V := W) (by omega) (x_ne HH v y a) ⟨b1, fun i => (HH.pol v y).nn (.inl (some i)) a, fun i hi => van _ (fun a => (HH.pol v y).nn (.inl (some i)) a) ((h3 i).2 hi)⟩ h1 fun i hi => (h3 i).2 hi
    refine ⟨a, d, ?_, hd⟩
    have p1 := (fr v z z0 h1.le h2).1
    have p2 := (fr v _ (x_ne HH v y a) (x_h HH v y a) (x_r HH v y a)).1
    rw [hd, dotProduct_smul, smul_eq_mul] at p1
    exact pos_of_mul_pos_left p1 p2.le
  · rcases V with b | ⟨v', a⟩
    · exact absurd ((tb _ _).1 h) id
    · obtain ⟨a', e, ha⟩ := (tb _ _).1 h
      exact ⟨a', congrArg Sum.inr e, ha⟩

/-! ## every realization -/
/-- SOURCE. st:ev1. w is any realization of the type P: vectors `wh V` for the names V of the vertices and a form `M F` for each facet F, with M_F(w_V) ≥ 0, and = 0 exactly if V lies on F. For each vertex v there are y_v in S and a linear bijection Ψ_v that takes the vertex vectors of R_v(y_v) to positive multiples of the w_V, and for p in I_v the form M_p ∘ Ψ_v is a positive multiple of p at y_v.
HAND PROOF. The facets q_k of R_v keep their vertices, so the lock (H3) gives y_v and Ψ_v. The vertices of R_v on p = 0 span this hyperplane, and M_p ∘ Ψ_v is 0 there and positive at the other vertices.
FIDELITY. Same statement; both spaces are R^(D+2). -/
theorem ev1 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) (v : G) :
    ∃ (y : Basic E0 H0) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)), (∃ c : U v → ℝ, ∀ a, 0 < c a ∧ wh (.inr ⟨v, a⟩) = c a • Ψ (xh v y a)) ∧
      ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ z = a * (KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z) := by
  have GG := Q.geo hD
  have HH := Q.HH
  obtain ⟨y, Ψ, c, hc⟩ := Q.lock v (fun a => wh (.inr ⟨v, a⟩)) (fun k => M (.inr ⟨v, k⟩)) fun k a => ⟨(hM _ _).1, (hM _ _).2.trans
    ⟨by rintro ⟨u0, q, hu⟩
        obtain rfl : a = u0 := by simpa using q
        exact hu, fun hu => ⟨a, rfl, hu⟩⟩⟩
  refine ⟨y, Ψ, ⟨c, hc⟩, fun i => second1 (HH.pol v y) (Zi := fun i u => Z v (.inl (some i)) u) (fun i u => HH.tab v y (.inl (some i)) u) hc fun a => ⟨(hM _ _).1, (hM _ _).2.trans ?_⟩⟩
  exact (HF_tab HH GG y (.inl (rrR C v i)) (.inr ⟨v, a⟩)).symm.trans (HH.tab v y (.inl (some i)) a)

/-- SOURCE. st:ev2: all points y_v are one point y in S, and after a change by positive factors all Ψ_v are one map Ψ.
HAND PROOF. At an edge {v, v'} the map Ψ_v'^(-1) Ψ_v takes the common forms at y_v to positive multiples of those at y_v'. By st:frame the numbers η_r, so u(y), and then y, agree, and the map is a positive multiple of the identity. The graph Γ_0 is connected.
FIDELITY. The hypotheses are the conclusions of st:ev1 for the y_v and Ψ_v that are used: the forms M_p, p in I_v, go to positive multiples of the p. No other property of w is used. -/
theorem ev2 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (yv : G → Basic E0 H0) (Ψ : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (h : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ v z = a * (KF C T (Hy (yv v)) (phy (yv v)) (sy (yv v)) (ty (yv v)) (ε (yv v)) κ (wy (yv v)) (rrR C v i) ⬝ᵥ z)) :
    ∃ (y : Basic E0 H0) (Ψ0 : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)), ∀ v, yv v = y ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ0 z = a • Ψ v z := by
  have GG := Q.geo hD
  have step : ∀ v v', adj C v v' → yv v = yv v' ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ v z = a • Ψ v' z := by
    intro v v' e
    obtain ⟨e1, a, a0, ha⟩ := GG.frame v v' e (yv v) (yv v') ((Ψ v).trans (Ψ v').symm) (by
      intro i i' q
      obtain ⟨a, a0, ha⟩ := h v i
      obtain ⟨b, b0, hb⟩ := h v' i'
      refine ⟨a / b, div_pos a0 b0, fun z => ?_⟩
      have h1 := hb ((Ψ v').symm (Ψ v z))
      rw [LinearEquiv.apply_symm_apply, ← q, ha] at h1
      show KF C T (Hy (yv v')) (phy (yv v')) (sy (yv v')) (ty (yv v')) (ε (yv v')) κ (wy (yv v')) (rrR C v i) ⬝ᵥ (Ψ v').symm (Ψ v z) = _
      rw [div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ b0.ne'])
    refine ⟨e1, a, a0, fun z => ?_⟩
    have h1 : (Ψ v').symm (Ψ v z) = a • z := ha z
    rw [LinearEquiv.symm_apply_eq] at h1
    rw [h1, map_smul]
  let v0 : G := Classical.arbitrary G
  refine ⟨yv v0, Ψ v0, fun v => ?_⟩
  induction C.con v0 v with
  | refl => exact ⟨rfl, 1, one_pos, fun z => (one_smul _ _).symm⟩
  | tail _ e ih =>
    obtain ⟨e1, a, a0, ha⟩ := ih
    obtain ⟨e2, b, b0, hb⟩ := step _ _ e
    exact ⟨e2.symm.trans e1, a * b, mul_pos a0 b0, fun z => by rw [ha, hb, smul_smul]⟩

/-- SOURCE. st:ev3: Ψ takes the vertex vectors of J_y to positive multiples of the vectors w_V. So w is equivalent to J_y.
HAND PROOF. For the vertices of the R_v this is st:ev1 and st:ev2. The vector w_i of the name (f_i, 0) is a common zero of the M_p with (f_i, 0) on p = 0, so Ψ^(-1) w_i is a common zero of these p at y, and by st:p3 it is a multiple of (f_i(y), 0). The factor is positive, because the form of a cut E^r_l, which is in some I_v, is positive at both vectors.
FIDELITY. y and Ψ are any point and map with the properties in st:ev1 and st:ev2: Ψ = a_v Ψ_v, y = y_v. `Eqv` in the conclusion is the equivalence of realizations: one linear bijection and positive factors. -/
theorem ev3 (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V))
    (y : Basic E0 H0) (Ψ0 : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (Ψ : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (hΨ : ∀ v, ∃ a : ℝ, 0 < a ∧ ∀ z, Ψ0 z = a • Ψ v z) (h1 : ∀ v, ∃ c : U v → ℝ, ∀ a, 0 < c a ∧ wh (.inr ⟨v, a⟩) = c a • Ψ v (xh v y a))
    (h2 : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ v z = a * (KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z)) :
    (∀ V, ∃ c : ℝ, 0 < c ∧ Ψ0 (XV fy xh y V) = c • wh V) ∧ Eqv (XV fy xh y) wh := by
  have GG := Q.geo hD
  have sec : ∀ v i, ∃ a : ℝ, 0 < a ∧ ∀ z, M (.inl (rrR C v i)) ⬝ᵥ Ψ0 z = a * (KF C T (Hy y) (phy y) (sy y) (ty y) (ε y) κ (wy y) (rrR C v i) ⬝ᵥ z) := fun v i => by
    obtain ⟨a, a0, ha⟩ := hΨ v
    obtain ⟨b, b0, hb⟩ := h2 v i
    exact ⟨a * b, mul_pos a0 b0, fun z => by rw [ha, dotProduct_smul, smul_eq_mul, hb, mul_assoc]⟩
  have key : ∀ V, ∃ c : ℝ, 0 < c ∧ Ψ0 (XV fy xh y V) = c • wh V := by
    rintro (b | ⟨v, a⟩)
    · set z := Ψ0.symm (wh (.inl b)) with hz
      have yz : wh (.inl b) = Ψ0 z := by rw [hz, LinearEquiv.apply_symm_apply]
      obtain ⟨a, ha⟩ := GG.fk y b z fun v i q => by
        obtain ⟨m, m0, hm⟩ := sec v i
        have h1 := (hM (.inl (rrR C v i)) (.inl b)).2.2 q
        rw [yz, hm] at h1
        exact (mul_eq_zero.1 h1).resolve_left m0.ne'
      have a0 : 0 < a := by
        obtain ⟨v, i, q⟩ := GG.f0 b
        obtain ⟨m, m0, hm⟩ := sec v i
        have h1 : 0 < M (.inl (rrR C v i)) ⬝ᵥ wh (.inl b) := lt_of_le_of_ne (hM _ _).1 fun e => q ((hM (.inl (rrR C v i)) (.inl b)).2.1 e.symm)
        rw [yz, hm, ha, dotProduct_smul, smul_eq_mul] at h1
        exact pos_of_mul_pos_left (pos_of_mul_pos_right h1 m0.le) (GG.fn _ _ _).1
      refine ⟨a⁻¹, inv_pos.2 a0, ?_⟩
      show Ψ0 (fy y b) = _
      rw [yz, ha, map_smul, smul_smul, inv_mul_cancel₀ a0.ne', one_smul]
    · obtain ⟨m, m0, hm⟩ := hΨ v
      obtain ⟨c, hc⟩ := h1 v
      refine ⟨m * (c a)⁻¹, mul_pos m0 (inv_pos.2 (hc a).1), ?_⟩
      show Ψ0 (xh v y a) = _
      rw [(hc a).2, hm, smul_smul, mul_assoc, inv_mul_cancel₀ (hc a).1.ne', mul_one]
  refine ⟨key, Ψ0, fun V => (key V).choose⁻¹, fun V => ?_⟩
  obtain ⟨c0, hc⟩ := (key V).choose_spec
  exact ⟨inv_pos.2 c0, by rw [hc, smul_smul, inv_mul_cancel₀ c0.ne', one_smul]⟩

/-- st:ev1 - st:ev3 together: every realization w of the type P is equivalent to J_y for one y in S -/
theorem every (Q : Gluing C T Hy phy sy uy fy ty ε κ ω β lam wy xh sh Z) (hD : 0 < D) (wh : B ⊕ (Σ v, U v) → EV (D + 2)) (M : (Option N ⊕ L × (Fin 3 ⊕ μ)) ⊕ (Σ v, S v) → EV (D + 2)) (hM : ∀ F V, 0 ≤ M F ⬝ᵥ wh V ∧ (M F ⬝ᵥ wh V = 0 ↔ Tb (rrR C) (zfR C) Z F V)) :
    ∃! y, Eqv (XV fy xh y) wh := by
  choose yv Ψ h1 h2 using ev1 Q hD wh M hM
  obtain ⟨y, Ψ0, h3⟩ := ev2 Q hD M yv Ψ h2
  have e : yv = fun _ => y := funext fun v => (h3 v).1
  subst e
  refine ⟨y, (ev3 Q hD wh M hM y Ψ0 Ψ (fun v => (h3 v).2) h1 h2).2, fun y' h' => ?_⟩
  exact dist_core Q.HH (Q.geo hD) (h'.trans (ev3 Q hD wh M hM y Ψ0 Ψ (fun v => (h3 v).2) h1 h2).2.symm)

/-- THE CONSTRUCTION EXISTS, so the hypotheses of `one_lattice`, `ev1`, `ev2`, `ev3` can be met, for each N.
HAND PROOF. Take β, ω, then rational vectors with a good star at every vertex (`good_vectors`), then κ_0 (`kap_ex`) and a rational κ < κ_0 with 8κ < ε_v for all v, then the small function ε(y) (`small_eps`), then the hosts (`served`).
FIDELITY. l is a number between 1/β and all entries of the a^r; ω > dβ + 1 is the paper's bound, d = D + 1. -/
theorem gluing_exists (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (R : ∀ y, Rlz C (Hy y) (phy y) (sy y) (uy y) (fy y))
    (Hr : ∀ n a, Reg E0 H0 fun y => Hy y n a) (pr : ∀ a, Reg E0 H0 fun y => phy y a) (sr : ∀ a, Reg E0 H0 fun y => sy y a) (ur : ∀ v a, Reg E0 H0 fun y => uy y v a) (fr : ∀ b a, Reg E0 H0 fun y => fy y b a) (tr : ∀ l a, Reg E0 H0 fun y => ty y l a)
    (t0 : ∀ y l, ty y l ⬝ᵥ uy y (C.e0 l) = 0) (t1 : ∀ y l, ty y l ⬝ᵥ uy y (C.e1 l) = 1) (wr : ∀ m, Reg E0 H0 fun y => wy y m) (hw' : ∀ y m, |wy y m| ≤ 1) (wi : Function.Injective wy)
    {a : Fin 3 ⊕ μ → Fin D → ℝ} (ha : CornerOK a) {l : ℝ} (hl : ∀ r i, l < a r i) (β0 : 0 < β) (hβ : 1 < l * β) {ω' : ℕ} (hω : ((D : ℝ) + 1) * β + 1 < ω') {ρ : ℝ} (ρ0 : 0 < ρ) (M : ℕ) :
    ∃ (T' : L → (Fin 3 ⊕ μ) → Fin D → ℚ) (κ' : ℚ) (lam : ℝ) (ε : Basic E0 H0 → ℝ) (U S : G → Type) (_ : ∀ v, Fintype (U v)) (_ : ∀ v, Fintype (S v)) (xh : ∀ v, Basic E0 H0 → U v → EV (D + 2)) (sh : ∀ v, Basic E0 H0 → S v → EV (D + 2)) (Z : ∀ v, Option (Fin (D + 1) ⊕ Fin D × (Fin 3 ⊕ μ)) ⊕ S v → U v → Prop),
      (∀ e r i, |(T' e r i : ℝ) - a r i| < ρ) ∧ Small ε ∧ Gluing C (fun e r i => (T' e r i : ℝ)) Hy phy sy uy fy ty ε κ' ω' β lam wy xh sh Z ∧ (∀ v, M ≤ Fintype.card (U v)) ∧
      (∀ v u, ∃ k : Basic E0 H0 → ℝ, (∀ y, 0 < k y) ∧ ∀ i, Reg E0 H0 fun y => k y * xh v y u i) ∧
      ∃ εv : ℝ, 8 * (κ' : ℝ) < εv ∧ (∀ v, GoodWith εv (hw D ω') (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ))) ∧
        ∀ [Fintype (PV C (fun e r i => (T' e r i : ℝ)) (ω' : ℝ))] y, ∃ x, ShapeAt C (fun e r i => (T' e r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ' (wy y) ω' εv x := by
  classical
  have D3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have l0 : 0 < l := by by_contra k; push Not at k; nlinarith
  have hω1 : (D : ℝ) + 1 < l * ((ω' : ℝ) - 1) := by
    have a1 := mul_lt_mul_of_pos_left (show ((D : ℝ) + 1) * β < (ω' : ℝ) - 1 by linarith) l0
    have a2 := mul_lt_mul_of_pos_right hβ (show (0 : ℝ) < (D : ℝ) + 1 by linarith)
    nlinarith
  have om : 2 * β < (ω' : ℝ) := by nlinarith
  obtain ⟨T', h1, h2, h3, h4⟩ := good_vectors (C := C) hD ha l0 hl hω1 ρ0
  have good : ∀ v, ∃ e, GoodWith e (hw D ω') (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ)) := fun v => good_iff.1 (h4 v)
  choose e he using good
  obtain ⟨κ1, k1, k11, k12, hκ⟩ := kap_ex (T := fun e r i => (T' e r i : ℝ)) (fun e r i => l0.trans_le ((h2 e).lo r i)) (fun e => (h2 e).sm) (B := (l * β - 1) / 4) (by linarith)
  have ev : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ v, 8 * κ < e v := eventually_all.2 fun v =>
    ((eventually_lt_nhds (show (0 : ℝ) < e v / 8 by have := (he v).2.1; positivity)).filter_mono nhdsWithin_le_nhds).mono fun κ h => by linarith
  obtain ⟨κ2, k2, hκ2⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (α := ℝ)).1 ev
  obtain ⟨κ', q0, q1⟩ := exists_rat_btwn (lt_min k1 k2)
  have q0' : (0 : ℚ) < κ' := by exact_mod_cast q0
  have q2 := q1.trans_le (min_le_left _ _)
  have h5 : ∀ v, 8 * (κ' : ℝ) < e v := hκ2 ⟨q0, (q1.trans_le (min_le_right _ _)).le⟩
  obtain ⟨lam, ε, sε, h6⟩ := small_eps (T := fun e r i => (T' e r i : ℝ)) cl R Hr pr sr ur fr tr t0 t1 hw' (fun e r i => (h2 e).lo r i) q0 (by linarith) (hκ.mono q2.le) β0 (by linarith) om
  -- one number for all v
  obtain ⟨εv, e1, e2⟩ : ∃ εv : ℝ, 8 * (κ' : ℝ) < εv ∧ ∀ v, εv ≤ e v := by
    obtain ⟨v0, hv0⟩ := Finite.exists_min e
    exact ⟨e v0, h5 v0, hv0⟩
  have gd : ∀ v, GoodWith εv (hw D ω') (LSR (C.q v) fun i r j => (T' (C.ed v i) r j : ℝ)) := fun v =>
    ⟨(he v).1, by linarith, fun s _ E H hne N h p a1 a2 a3 a4 => (he v).2.2 s E H hne N h p a1 a2 (fun y a => (a3 y a).trans_le (e2 v)) fun y i a => (a4 y i a).trans_le (e2 v)⟩
  have sv := fun v => served hne R Hr sr tr wr t0 t1 hw' sε.reg sε.pos q0' (fun y v l => (h6 y).2 v l) (εv := εv) (by linarith) v (by have := gd v; push_cast at this ⊢; exact this) M
  choose U S iU iS xh sh Z hN g1 g2 g3 g4 g5 g6 using sv
  have nr := fun y v => sg_near (T := fun e r i => (T' e r i : ℝ)) (R y) (t0 y) (t1 y) (hw' y) (sε.pos y) q0 v ((h6 y).2 v)
  have sh' : ∀ [Fintype (PV C (fun e r i => (T' e r i : ℝ)) (ω' : ℝ))] y, ∃ x, ShapeAt C (fun e r i => (T' e r i : ℝ)) (Hy y) (phy y) (sy y) (fy y) (ty y) (ε y) κ' (wy y) ω' εv x := fun y =>
    shapeAt (by omega) (R y) (h6 y).1 (fun v => star_near (by omega) (gd v) fun i j => (nr y v i j).trans_lt (by linarith)) fun v i j => (nr y v i j).trans_lt (by linarith)
  letI : Fintype (PV C (fun e r i => (T' e r i : ℝ)) (ω' : ℝ)) := Fintype.ofFinite _
  refine ⟨T', κ', lam, ε, U, S, iU, iS, xh, sh, Z, h1, sε, ⟨R, t0, t1, fun y => (h6 y).1, q0, h3, wi, fun y v => ?_, ?_, fun v w t ht => ?_⟩, hN, g5, εv, e1, gd, sh'⟩
  · obtain ⟨x, hx⟩ := sh' y; exact (hx.star v).1
  · simp only [Rat.cast_natCast] at g1 g2 g3
    exact ⟨g1, g2, g3, g4⟩
  · obtain ⟨y, Ψ, c, hc, -⟩ := g6 v w t ht; exact ⟨y, Ψ, c, hc⟩

end fam

end PLM3
