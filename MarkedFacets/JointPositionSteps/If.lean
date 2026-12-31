/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.JointPositionSteps.SignList
public import MarkedFacets.JointPositionSteps.OneBasicSet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The half "if".

Let s be the sign list, K a rational member of Wd s (`rat_member`) and N the number of `poly_W`. Let E be the set of all (g, l, r, p_0, .., p_N) with g in Z, l in position, sigma = 1 on all vectors of g, r a basis of sigma = 0, p_0 = K, all segments p_i p_(i+1) in Wd s, and the first columns of p_N the frames of g in the basis r. E is given by a formula over Q (`mem_sa`), and each joint class in Z has a member of E over it. By `sa_iff_reg`, E is the image of ONE basic set S over Q under a regular map. So S carries a regular family g with regular forms, bases and nodes. The chain of the N segments gives a homotopy in the class of continuous semialgebraic maps from the constant K to the frames (`chain`). This is the condition of the theorem `PT4.De.theoremB` on families of marked faces with the identity of S as the model. That theorem gives a polytope; its realizations have exactly the joint classes of the g(y), and these are the classes in Z.

=== STATEMENTS
`if_core`, `if_part`, D >= 3, at least two marked faces: if Z is not empty, is a union of joint classes, has only possible members, is semialgebraic over Q and has one relative orientation for any two marked facets, then Z is a full set.

=== FIDELITY
The theorem on families is used only through its statement. No published theorem is a hypothesis.
-/

open Matrix Module MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.Jp
open PT4.Dw PT4.Dm PT4.Dma.C1 PT4.Noc unitInterval
open PT4.Ari (Basic)
open PT4.GConv (Vf rk vf_empty isFace_vf rk_univ rk_fac)
open PT4.Mx (CrnX)
open PT4.Jc
open PT4.Jl (CV mem_congr cls_one cls_zero cls_sub)
open PT4.Jk (KCls bc bc_cdt cdt_kcls ph0 ph1 ph_or ph0_0 ph0_1 ph1_0 ph1_1)
open PT4.Dg (sameJD_refl)
open PT4.Jc (basic_dn)
open PT4.Jf (cd_cls cd_pullD symm_cd)
open PT4.Jf (CsF CsG csF_eq csG_eq)
open PT4.Fp (Reg)
open PT4Fin (Eh hom)
open PT4.Coo (Jd jd_ve vf_ve)
open PT4.Sa (SemiAlg)

/-! ## 1. The classes of one joint position -/
section cls
variable {D : ℕ} {J : Type} {V : J → Type}

theorem sj_symm {g h : ∀ j, V j → EV (D + 2)} (H : SameJD g h) : SameJD h g := by
  obtain ⟨T, k, hk⟩ := H
  refine ⟨T.symm, fun j v => (k j v)⁻¹, fun j v => ⟨inv_pos.2 (hk j v).1, ?_⟩⟩
  have := congrArg T.symm (hk j v).2
  rw [T.symm_apply_apply, map_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ (hk j v).1.ne', one_smul]

theorem sj_trans {g h i : ∀ j, V j → EV (D + 2)} (H : SameJD g h) (H' : SameJD h i) : SameJD g i := by
  obtain ⟨T, k, hk⟩ := H
  obtain ⟨T', k', hk'⟩ := H'
  exact ⟨T.trans T', fun j v => k j v * k' j v, fun j v => ⟨mul_pos (hk j v).1 (hk' j v).1, by rw [LinearEquiv.trans_apply, (hk j v).2, map_smul, (hk' j v).2, smul_smul]⟩⟩

theorem jm_same {U : Type} {g h : ∀ j, V j → EV (D + 2)} {w : U → Fin (D + 1) → ℝ} {e : ∀ j, V j → U} (H : JointMD g w e) (H' : SameJD g h) : JointMD h w e := by
  obtain ⟨T, k, hk⟩ := H
  obtain ⟨T', k', hk'⟩ := H'
  exact ⟨T.trans T', fun j v => k j v * k' j v, fun j v => ⟨mul_pos (hk j v).1 (hk' j v).1, by rw [LinearEquiv.trans_apply, (hk j v).2, map_smul, (hk' j v).2, smul_smul]⟩⟩

theorem jm_two {U : Type} {g h : ∀ j, V j → EV (D + 2)} {w : U → Fin (D + 1) → ℝ} {e : ∀ j, V j → U} (H : JointMD g w e) (H' : JointMD h w e) : SameJD g h := by
  obtain ⟨T, k, hk⟩ := H
  obtain ⟨T', k', hk'⟩ := H'
  refine ⟨T.symm.trans T', fun j v => (k j v)⁻¹ * k' j v, fun j v => ⟨mul_pos (inv_pos.2 (hk j v).1) (hk' j v).1, ?_⟩⟩
  have : T.symm (g j v) = (k j v)⁻¹ • PT4Fin.hom w (e j v) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, (hk j v).2, smul_smul, inv_mul_cancel₀ (hk j v).1.ne', one_smul]
  rw [LinearEquiv.trans_apply, this, map_smul, (hk' j v).2, smul_smul]
end cls

/-! ## 2. A chain of segments gives a homotopy in the class -/
section chain
variable {D : ℕ} {J S : Type} {G : Set (I × S → ℝ)}

theorem chain (hG : KCls G) {X : Set (J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)} (P : ℕ → S → J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) (hP : ∀ i j a b, (fun y => P i y j a b) ∈ bc G) (h0 : ∀ y, P 0 y ∈ X) :
    ∀ n : ℕ, (∀ i < n, ∀ y, Sg X (P i y) (P (i + 1) y)) → ∃ H : I × S → J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ, (∀ j a b, (fun z => H z j a b) ∈ G) ∧ (∀ z, H z ∈ X) ∧ (∀ y, H (0, y) = P 0 y) ∧ ∀ y, H (1, y) = P n y
  | 0, _ => ⟨fun z => P 0 z.2, fun j a b => hP 0 j a b, fun z => h0 z.2, fun _ => rfl, fun _ => rfl⟩
  | n + 1, hS => by
    obtain ⟨H, h1, h2, h3, h4⟩ := chain hG P hP h0 n fun i hi => hS i (by omega)
    refine ⟨fun z => H (ph0 z.1, z.2) + (ph1 z.1 : ℝ) • (P (n + 1) z.2 - P n z.2), fun j a b => ?_, fun z => ?_, fun y => ?_, fun y => ?_⟩
    · exact hG.cls.add _ (hG.r0 _ (h1 j a b)) _ (hG.cls.mul _ (hG.r1 _ hG.tm) _ (cls_sub hG.cls (hP (n + 1) j a b) (hP n j a b)))
    · rcases ph_or z.1 with q | q
      · beta_reduce; rw [q]
        simp only [Set.Icc.coe_zero, zero_smul, add_zero]; exact h2 _
      · beta_reduce; rw [q, h4]
        have := hS n (Nat.lt_succ_self n) z.2 (ph1 z.1) (ph1 z.1).2.1 (ph1 z.1).2.2
        convert this using 1
        rw [sub_smul, one_smul, smul_sub]; abel
    · beta_reduce; rw [ph0_0, ph1_0, h3]; simp
    · beta_reduce; rw [ph0_1, ph1_1, h4]; simp
end chain

/-! ## 3. One rational member of the space of the matrix lists -/
theorem rat_member {D : ℕ} (hD : 2 ≤ D) {J : Type} [Fintype J] (s : J → ℚ) (s0 : ∀ j, s j ≠ 0) : ∃ K : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℚ, (fun j => (K j).map ((↑) : ℚ → ℝ)) ∈ Wd (fun j => (s j : ℝ)) := by
  classical
  let ν : J → ℚ := fun j => ((Fintype.equivFin J j : ℕ) : ℚ)
  have hν : ∀ i j, ν i = ν j → i = j := fun i j h => (Fintype.equivFin J).injective (Fin.ext (Nat.cast_injective (R := ℚ) h))
  let i1 : Fin (D + 1) := ⟨1, by omega⟩
  have i10 : i1 ≠ 0 := fun h => by simpa [i1] using congrArg Fin.val h
  have l0 : (0 : Fin (D + 1)) ≠ Fin.last D := fun h => by have := congrArg Fin.val h; simp at this; omega
  let e : J → Fin (D + 1) → ℚ := fun j n => if n = Fin.last D then s j else 1
  let K : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℚ := fun j => Matrix.transvection i1 0 (ν j) * Matrix.diagonal (e j)
  have hdet : ∀ j, (K j).det = s j := fun j => by
    simp only [K, det_mul, Matrix.det_transvection_of_ne _ _ i10, det_diagonal, one_mul, e]; simp
  have hc : ∀ j a, K j a 0 = Matrix.transvection i1 0 (ν j) a 0 := fun j a => by
    simp only [K, Matrix.mul_diagonal, e, l0, ite_false, mul_one]
  have c0 : ∀ j, K j 0 0 = 1 := fun j => by rw [hc]; simp [Matrix.transvection, Matrix.single, i10]
  have c1 : ∀ j, K j i1 0 = ν j := fun j => by rw [hc]; simp [Matrix.transvection, Matrix.single, i10]
  refine ⟨K, fun j => ?_, fun i j ij t t0 q => ij (hν i j ?_)⟩
  · have : ((K j).map ((↑) : ℚ → ℝ)).det = ((K j).det : ℝ) := ((algebraMap ℚ ℝ).map_det (K j)).symm
    rw [this, hdet]; exact mul_self_pos.2 (Rat.cast_ne_zero.2 (s0 j))
  · have q0 : ((K i 0 0 : ℚ) : ℝ) = t * ((K j 0 0 : ℚ) : ℝ) := congrFun q 0
    have q1 : ((K i i1 0 : ℚ) : ℝ) = t * ((K j i1 0 : ℚ) : ℝ) := congrFun q i1
    rw [c0, c0, Rat.cast_one, mul_one] at q0
    rw [c1, c1, ← q0, one_mul] at q1
    exact_mod_cast q1

/-! ## 4. The set of the members with their paths -/
section mem
variable {D N : ℕ} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- the coordinates: the lists, the forms, a basis of sigma = 0, the N + 1 nodes of a path of matrix lists -/
abbrev Ix (D N : ℕ) (J : Type) (V : J → Type) : Type := ((Σ j, V j) × Fin (D + 2)) ⊕ (J × Fin (D + 2)) ⊕ (Fin (D + 1) × Fin (D + 2)) ⊕ (Fin (N + 1) × J × Fin (D + 1) × Fin (D + 1))

def xg (x : Ix D N J V → ℝ) : ∀ j, V j → EV (D + 2) := fun j u a => x (.inl (⟨j, u⟩, a))
def xl (x : Ix D N J V → ℝ) : J → EV (D + 2) := fun j a => x (.inr (.inl (j, a)))
def xr (x : Ix D N J V → ℝ) : Fin (D + 1) → EV (D + 2) := fun k a => x (.inr (.inr (.inl (k, a))))
def xp (x : Ix D N J V → ℝ) (i : ℕ) : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := fun j a b => x (.inr (.inr (.inr (⟨min i N, by omega⟩, j, a, b))))

/-- the frame of a normal member, with polynomial entries -/
noncomputable def pc (g : ∀ j, V j → EV (D + 2)) (j : J) : EV (D + 2) := (Fintype.card (V j) : ℝ)⁻¹ • ∑ u, g j u
noncomputable def pp (g : ∀ j, V j → EV (D + 2)) : EV (D + 2) := (Fintype.card J : ℝ)⁻¹ • ∑ j, pc g j
noncomputable def pfr (g : ∀ j, V j → EV (D + 2)) (j : J) {a : ℕ} (w : Fin (a + 1) → V j) : Fin (a + 1) → EV (D + 2) :=
  Fin.cons (pc g j - pp g) fun i : Fin a => g j (w i.succ) - g j (w 0)

theorem fra_pfr {g : ∀ j, V j → EV (D + 2)} {l : J → EV (D + 2)} (h : ∀ j u, sgD l ⬝ᵥ g j u = 1) (j : J) {a : ℕ} (w : Fin (a + 1) → V j) : fra l g j w = pfr g j w := by
  have n1 : ∀ j u, nr (sgD l) (g j) u = g j u := fun j u => by show (sgD l ⬝ᵥ g j u)⁻¹ • g j u = _; rw [h, inv_one, one_smul]
  unfold fra pfr pp pc pD ctD
  simp only [n1]

variable (Z : Set (∀ j, V j → EV (D + 2))) (s : J → ℚ) (K : J → Matrix (Fin (D + 1)) (Fin (D + 1)) ℚ) {dm : J → ℕ} (v : ∀ j, Fin (dm j + 1) → V j) (hd : ∀ j, dm j + 1 ≤ D + 1)

/-- x is a normal member of Z with its forms, its frames and a path from K to its completed matrices -/
def Mem (x : Ix D N J V → ℝ) : Prop :=
  (((fun p => x (.inl p)) : (Σ j, V j) × Fin (D + 2) → ℝ) ∈ {x : (Σ j, V j) × Fin (D + 2) → ℝ | (fun j v a => x (⟨j, v⟩, a)) ∈ Z}) ∧
  (∀ j u, xl x j ⬝ᵥ xg x j u = 0) ∧ (∀ i j, i ≠ j → ∀ u, 0 < xl x i ⬝ᵥ xg x j u) ∧ (∀ j u, sgD (xl x) ⬝ᵥ xg x j u = 1) ∧ (∀ k, sgD (xl x) ⬝ᵥ xr x k = 0) ∧
  ¬ (Matrix.of (Fin.cons (sgD (xl x)) (xr x)) : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ).det = 0 ∧
  (∀ j a b, xp x 0 j a b = ((K j a b : ℚ) : ℝ)) ∧ (∀ i : Fin N, Sg (Wd fun j => (s j : ℝ)) (xp x i) (xp x (i + 1))) ∧
  ∀ j n b, pfr (xg x) j (v j) n b = ∑ k, xp x N j k (Fin.castLE (hd j) n) * xr x k b

theorem Pol.dot {k : Type} {n : ℕ} {u w : (k → ℝ) → EV n} (hu : ∀ a, Pol fun y => u y a) (hw : ∀ a, Pol fun y => w y a) : Pol fun y => u y ⬝ᵥ w y := Pol.sum _ fun a => (hu a).mul (hw a)

theorem mem_sa (hZ : SemiAlgF Z) : SemiAlg {x : Ix D N J V → ℝ | Mem Z s K v hd x} := by
  have pg : ∀ j u a, Pol fun x : Ix D N J V → ℝ => xg x j u a := fun j u a => Pol.crd _
  have pl : ∀ j a, Pol fun x : Ix D N J V → ℝ => xl x j a := fun j a => Pol.crd _
  have pr : ∀ k a, Pol fun x : Ix D N J V → ℝ => xr x k a := fun k a => Pol.crd _
  have ppp : ∀ i j a b, Pol fun x : Ix D N J V → ℝ => xp x i j a b := fun i j a b => Pol.crd _
  have ps : ∀ a, Pol fun x : Ix D N J V → ℝ => sgD (xl x) a := fun a => by
    have := Pol.sum (Finset.univ : Finset J) fun j => pl j a
    simpa only [sgD, Finset.sum_apply] using this
  have pcc : ∀ j a, Pol fun x : Ix D N J V → ℝ => pc (xg x) j a := fun j a => by
    have := (Pol.con (k := Ix D N J V) ((Fintype.card (V j) : ℚ)⁻¹)).mul (Pol.sum (Finset.univ : Finset (V j)) fun u => pg j u a)
    simpa only [pc, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Rat.cast_inv, Rat.cast_natCast] using this
  have ppc : ∀ a, Pol fun x : Ix D N J V → ℝ => pp (xg x) a := fun a => by
    have := (Pol.con (k := Ix D N J V) ((Fintype.card J : ℚ)⁻¹)).mul (Pol.sum (Finset.univ : Finset J) fun u => pcc u a)
    simpa only [pp, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Rat.cast_inv, Rat.cast_natCast] using this
  have pf : ∀ j n b, Pol fun x : Ix D N J V → ℝ => pfr (xg x) j (v j) n b := fun j n b => by
    refine Fin.cases ?_ (fun n => ?_) n
    · exact (pcc j b).sub (ppc b)
    · exact (pg j _ b).sub (pg j _ b)
  refine Dq.and (Dq.comp hZ fun p => Pol.crd _) ?_
  refine Dq.and (Dq.fin fun j => Dq.fin fun u => Dq.eq (Pol.dot (pl j) (pg j u)) Pol.zero) ?_
  refine Dq.and (Dq.fin fun i => Dq.fin fun j => (Dq.triv _).imp (Dq.fin fun u => Dq.lt Pol.zero (Pol.dot (pl i) (pg j u)))) ?_
  refine Dq.and (Dq.fin fun j => Dq.fin fun u => Dq.eq (Pol.dot ps (pg j u)) Pol.one) ?_
  refine Dq.and (Dq.fin fun k => Dq.eq (Pol.dot ps (pr k)) Pol.zero) ?_
  refine Dq.and (Dq.eq (Pol.det fun a b => ?_) Pol.zero).not ?_
  · refine Fin.cases ?_ (fun a => ?_) a
    exacts [ps b, pr a b]
  refine Dq.and (Dq.fin fun j => Dq.fin fun a => Dq.fin fun b => Dq.eq (ppp 0 j a b) (Pol.con _)) ?_
  refine Dq.and (Dq.fin fun i => dq_sg (ppp i) (ppp (i + 1))) ?_
  exact Dq.fin fun j => Dq.fin fun n => Dq.fin fun b => Dq.eq (pf j n b) (Pol.sum _ fun k => (ppp N j k _).mul (pr k b))
end mem

/-! ## 5. IF -/
section final
variable {D : ℕ} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {dm : J → ℕ} {Z : Set (∀ j, V j → EV (D + 2))}

/-- IF, with the face lists and the forms in the place of "possible" -/
theorem if_core (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) (ne : Z.Nonempty) (sat : ∀ g ∈ Z, ∀ h, SameJD g h → h ∈ Z) (K : ∀ g ∈ Z, ∀ j, FacA (dm j) (L j) (g j)) (hl : ∀ g ∈ Z, ∃ l, PosMD g l) (sa : SemiAlgF Z) (O : OneOri L dm Z) : FullSet L dm Z := by
  classical
  obtain ⟨g0, z0⟩ := id ne
  obtain ⟨u, u1, u2⟩ := O
  have ex : ∀ k, ∃ w : Fin (dm k + 1) → V k, CrnX (L k) w ∧ ∀ h : dm k = D, (fun n => w (Fin.cast (by rw [h]) n)) = u k := fun k => by
    by_cases h : dm k = D
    · exact ⟨_, crn_cast' h (u1 k h), fun _ => rfl⟩
    · obtain ⟨w, hw⟩ := crn_exD (K g0 z0 k)
      exact ⟨w, hw, fun q => absurd q h⟩
  choose v C hv using ex
  have neJ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let j1 : J := Classical.arbitrary J
  obtain ⟨s, s0, hd, hs⟩ := signs (by omega) J2 ne K hl C fun i j ij hi hj g hg h hh => by rw [hv i hi, hv j hj]; exact u2 i j ij hi hj g hg h hh
  obtain ⟨N, hN⟩ := poly_W (J := J) hD
  obtain ⟨Kq, hK⟩ := rat_member (D := D) (by omega) s s0
  -- each member has a normal form with a path
  have ex : ∀ g ∈ Z, ∃ x : Ix D N J V → ℝ, Mem Z s Kq v hd x ∧ SameJD (xg x) g := fun g hg => by
    obtain ⟨l, P⟩ := hl g hg
    obtain ⟨g', q1, P', q2⟩ := scale_one J2 P
    have hg' := sat g hg g' q1
    obtain ⟨r, B, r1, r2, b1, b2⟩ := hs g' hg' l P'
    obtain ⟨p, p0, p1, p2⟩ := (hN (fun j => (s j : ℝ)) (fun j => Rat.cast_ne_zero.2 (s0 j)) _ hK _ b1).nodes
    let x : Ix D N J V → ℝ := Sum.elim (fun q => g' q.1.1 q.1.2 q.2) (Sum.elim (fun q => l q.1 q.2) (Sum.elim (fun q => r q.1 q.2) fun q => p q.1 q.2.1 q.2.2.1 q.2.2.2))
    have e1 : xg x = g' := rfl
    have e2 : xl x = l := rfl
    have e3 : xr x = r := rfl
    have e4 : ∀ i ≤ N, xp x i = p i := fun i hi => by
      show p (min i N) = p i; rw [min_eq_left hi]
    refine ⟨x, ⟨hg', P'.z, P'.p, q2, r2, ?_, fun j a b => ?_, fun i => ?_, fun j n b => ?_⟩, sj_symm q1⟩
    · have s1 := sg_ne J2 P' j1 (v j1 0)
      exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 (cons_li r1 r2 (X := sgD l) fun q => s1 (dotProduct_self_eq_zero.1 q))))
    · rw [e4 0 (Nat.zero_le _), p0]; rfl
    · rw [e4 _ i.2.le, e4 _ i.2]; exact p2 i i.2
    · rw [e4 N le_rfl, p1, e1, ← fra_pfr q2, b2, Finset.sum_apply]; rfl
  -- a regular family over a basic set
  obtain ⟨κ, fκ, T, G, hT, nT, rG, hR⟩ := PT4.Sa.sa_iff_reg.1 ⟨by obtain ⟨x, hx, -⟩ := ex g0 z0; exact ⟨x, hx⟩, mem_sa (N := N) Z s Kq v hd sa⟩
  have hm : ∀ y, Mem Z s Kq v hd (G y) := fun y => by
    have : G y ∈ {x : Ix D N J V → ℝ | Mem Z s Kq v hd x} := by rw [hR]; exact Set.mem_range_self y
    exact this
  obtain ⟨E, H, rfl⟩ := hT
  have _ : Fintype κ := Fintype.ofFinite κ
  let S : Set (κ → ℝ) := PT4.Ari.Basic E H
  let F : S → Ix D N J V → ℝ := G
  have rF : ∀ i, PT4.Fp.Reg E H fun y => F y i := rG
  have cF : ∀ i, (fun y => F y i) ∈ CD S := fun i => expl_cd (.reg (rF i))
  have hF : ∀ y, Mem Z s Kq v hd (F y) := hm
  have PF : ∀ y, PosMD (xg (F y)) (xl (F y)) := fun y => ⟨(hF y).2.1, (hF y).2.2.1⟩
  have mZ : ∀ y, xg (F y) ∈ Z := fun y => (hF y).1
  have cnd : CndD E H L dm fun y => xg (F y) := by
    refine ⟨κ, inferInstance, E, H, Homeomorph.refl _, fun y => xg (F y), fun i => PT4.Fp.Reg.coord i, fun j u a => rF _, fun y => sameJD_refl _, fun y j => K _ (mZ y) j, ?_⟩
    rw [csF_eq (basic_dn _ _), csG_eq (basic_dn _ _)]
    refine ⟨fun j y => xl (F y) j, v, fun j i => cF _, PF, C, fun y => xr (F y), fun j y => fun k n => xp (F y) N j k (Fin.castLE (hd j) n), fun k a => cF _, fun y => ?_, fun y k => (hF y).2.2.2.2.1 k, fun y j n => ?_, ?_⟩
    · have := (hF y).2.2.2.2.2.1
      have h1 := Matrix.linearIndependent_row_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 this))
      exact (linearIndependent_finCons.1 h1).1
    · refine (fra_pfr (l := xl (F y)) (hF y).2.2.2.1 j (v j) ▸ (fra_eq (l := xl (F y)) (g := xg (F y)) v j ▸ rfl : mXD (xl (F y)) (xg (F y)) v j n = fra (xl (F y)) (xg (F y)) j (v j) n)).trans ?_
      funext b
      rw [(hF y).2.2.2.2.2.2.2.2 j n b, Finset.sum_apply]; rfl
    · obtain ⟨Hm, h1, h2, h3, h4⟩ := chain (cdt_kcls S) (X := Wd fun j => (s j : ℝ)) (fun i y => xp (F y) i) (fun i j a b => by rw [bc_cdt]; exact cF _) (fun y => by
          have : xp (F y) 0 = fun j => (Kq j).map ((↑) : ℚ → ℝ) := by funext j; ext a b; exact (hF y).2.2.2.2.2.2.1 j a b
          rw [this]; exact hK) N fun i hi y => (hF y).2.2.2.2.2.2.2.1 ⟨i, hi⟩
      refine ⟨fun j k n => ((Kq j k (Fin.castLE (hd j) n) : ℚ) : ℝ), fun j z => fun k n => Hm z j k (Fin.castLE (hd j) n), fun j a n => h1 _ _ _, fun z => ⟨fun j => ?_, fun i j ij t t0 => (h2 z).2 i j ij t t0⟩, fun j y => ?_, fun j y => ?_⟩
      · have d0 : (Hm z j).det ≠ 0 := fun q => by have := (h2 z).1 j; rw [q, mul_zero] at this; exact lt_irrefl _ this
        rw [← det_transpose] at d0
        have := Matrix.linearIndependent_row_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 d0))
        exact this.comp (Fin.castLE (hd j)) (Fin.castLE_injective _)
      · funext k n
        show Hm (0, y) j k _ = _
        rw [h3]; exact (hF y).2.2.2.2.2.2.1 j k _
      · funext k n
        show Hm (1, y) j k _ = _
        rw [h4]
  obtain ⟨U, fU, Q, e, _, _, _, _, _, _, _, q2, q3, M, q5, q6⟩ := (PT4.De.theoremB hD κ E H nT J V L dm (fun y => xg (F y)) J2).2 cnd
  obtain ⟨y0, hy0⟩ := id nT
  obtain ⟨Θ, -, t1, t2⟩ := q6 ⟨y0, hy0⟩
  refine ⟨U, fU, Q ⟨y0, hy0⟩, e, ⟨q2 _, M _, q5 _⟩, fun g => ⟨fun hg => ?_, fun ⟨w, w1, w2, w3⟩ => ?_⟩⟩
  · obtain ⟨x, hx, hs⟩ := ex g hg
    have : x ∈ Set.range G := by rw [← hR]; exact hx
    obtain ⟨y, rfl⟩ := this
    have := t2 ⟨Q y, q2 y, q3 _ y⟩
    rw [(t1 ⟨Q y, q2 y, q3 _ y⟩ y).2 (PT4.G.proj_refl _)] at this
    exact ⟨Q y, q2 y, q3 _ y, jm_same this hs⟩
  · have := t2 ⟨w, w1, w2⟩
    exact sat _ (mZ _) g (jm_two this w3)

theorem if_part (hD : 3 ≤ D) (J2 : 2 ≤ Fintype.card J) (ne : Z.Nonempty) (sat : ∀ g ∈ Z, ∀ h, SameJD g h → h ∈ Z) (pos : ∀ g ∈ Z, Possible L dm g) (sa : SemiAlgF Z) (O : SameOri L dm Z) : FullSet L dm Z :=
  if_core hD J2 ne sat (fun g hg => (pos_facts (pos g hg)).1) (fun g hg => (pos_facts (pos g hg)).2) sa (same_one ne (fun g hg => (pos_facts (pos g hg)).1) O)
end final

end PT4.Jp
