/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointBounded.Deformation
public import Library.FacetsJointBounded.NoWeld

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The exact theorem for bounded families of m facets, with no hypothesis.
Let Ho be the homotopy, Ho(0, y) = kappa, Ho(1, y) = A(y), and h_q the deformation into the compact part K. Put H'(t, y) = h_(1 - p1(t))(Ho(p0(t), y)), p0(t) = min(1, 2t), p1(t) = max(0, 2t - 1). For each t, p1(t) = 0 or p0(t) = 1. In the first case the value is h_1 of something, so in K. In the second case it is h_(1 - p1(t))(A(y)), and A(y) = AK(nf y) for the system nf y of the compact set K0, so it is in the compact image of [0,1] x K0. At t = 0 it is h_1(kappa), constant; at t = 1 it is h_0(A(y)) = A(y). The entries of H' are in the class of the homotopies, because this class has +, *, inverse, square root (`hh_cls`) and the two reparametrizations.

Notes on the statements. No hypothesis but those of the statement; no cited theorem.

=== STATEMENTS
* bnd_of, ifBT, bnd_iff : The exact theorem for bounded families of m facets, with no hypothesis.
-/

/-! # Facets joint bounded: exact

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix PT4.Ari MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.JrT

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq PT4.JqBd unitInterval

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- **A NULL-HOMOTOPY IN W_m CAN BE PUT INTO A COMPACT PART OF W_m** -/
theorem bnd_of {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {j0 : J} (J2 : 2 ≤ Fintype.card J) {g : Basic E H → ∀ j, V j → EV 5} (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndT j0 L g) : BndFr j0 L g := by
  classical
  obtain ⟨l, a, b, c, d, B, B', A, P, R, k, K0, D, κ, Ho, u1, u2, u3, u4, u5, u6⟩ := D
  rw [csG_eq (basic_dn E H)] at u1
  have hG := PT4.Jk.cdt_kcls (Basic E H)
  obtain ⟨h, KC, cC, sC, hp, hcl⟩ := defo j0
  let zH : I × Basic E H → Md J := fun x j a b => Ho j x a b
  have hW : ∀ x, zH x ∈ W1 j0 := fun x => ⟨⟨fun j => u2 j x, fun i j ij t t0 => u4 x i j ij t t0⟩, fun a b => by show Ho j0 x a b = _; rw [u3]⟩
  -- the matrices of the systems of K0
  obtain ⟨AK, a1, a2⟩ := PT4.JqE.A_ex (S := K0) (g := fun x => x.1.1) (l := fun j x => x.1.2 j) J2 (fun x => (D.sK x.1 x.2).2) (fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val))))
    (fun j i => (continuous_apply i).comp ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))) (fun x => (D.sK x.1 x.2).1) D.cor j0
  let zK : K0 → Md J := fun x j a b => AK j x a b
  have aW : ∀ x : K0, zK x ∈ W1 j0 := fun x => ⟨⟨fun j => PT4.JqE.wm_det J2 (fun x : K0 => (D.sK x.1 x.2).2) (fun x => (D.sK x.1 x.2).1) D.cor a1 j x, fun i j ij t t0 => PT4.JqE.wm_col J2 (fun x : K0 => (D.sK x.1 x.2).1) a1 x i j ij t t0⟩,
    fun a b => by show AK j0 x a b = _; rw [PT4.JqE.wm_one J2 (fun x : K0 => (D.sK x.1 x.2).2) (fun x => (D.sK x.1 x.2).1) D.cor a1 x]⟩
  let nf : Basic E H → K0 := fun y => ⟨_, D.mK y⟩
  have eA : A = fun j y => AK j (nf y) := PT4.JqE.A_uniq J2 fac D.pos D.cor D.rel fun y j n => by
    have h1 := a1 (nf y) j n
    have m := fun j n => mM_nf J2 (D.pos y) (D.rp y) (D.k0 y) a b c d j n
    have h2 : P y *ᵥ mM (fun j => l j y) (g y) a b c d j n = ∑ i, AK j (nf y) i n • (P y *ᵥ mM (fun j => l j y) (g y) a b c d j0 i) := by
      rw [← m j n]; simp only [← m j0 _]; exact h1
    have h3 := congrArg (R y *ᵥ ·) h2
    simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, D.rp, one_mulVec] at h3
    exact h3
  have z1 : ∀ y, zH (1, y) = zK (nf y) := fun y => by funext j a b; show Ho j (1, y) a b = AK j (nf y) a b; rw [u6, eA]
  -- the new homotopy
  let Zn : I × Basic E H → Md J := fun x => h (1 - (PT4.Jk.ph1 x.1 : ℝ)) (zH (PT4.Jk.ph0 x.1, x.2))
  have q01 : ∀ t : I, 0 ≤ 1 - (PT4.Jk.ph1 t : ℝ) ∧ 1 - (PT4.Jk.ph1 t : ℝ) ≤ 1 := fun t => ⟨sub_nonneg.2 (PT4.Jk.ph1 t).2.2, sub_le_self _ (PT4.Jk.ph1 t).2.1⟩
  have Zd : ∀ j a b, (fun x => Zn x j a b) ∈ CDT (Basic E H) := hcl _ _ hG.cls (fun x => 1 - (PT4.Jk.ph1 x.1 : ℝ)) (PT4.Jl.cls_sub hG.cls (PT4.Jl.cls_one hG.cls) (hG.r1 _ hG.tm)) (fun x => zH (PT4.Jk.ph0 x.1, x.2)) (fun j a b => hG.r0 _ (u1 j a b)) fun x => hW _
  obtain ⟨y0, hy0⟩ := ne
  have : CompactSpace K0 := isCompact_iff_compactSpace.1 D.cK
  let Z2 : Set (Md J) := Set.range fun x : I × K0 => h (x.1 : ℝ) (zK x.2)
  have Z2c : IsCompact Z2 := isCompact_range (continuous_pi fun j => continuous_pi fun a => continuous_pi fun b =>
    hcl (I × K0) {f | Continuous f} (PT4.Jl.cont_cls _) (fun x => (x.1 : ℝ)) (continuous_subtype_val.comp continuous_fst) (fun x => zK x.2) (fun j a b => (a2 j a b).comp continuous_snd) (fun x => aW _) j a b)
  refine ⟨l, a, b, c, d, B, B', A, P, R, k, K0, fun j => of (Zn (0, ⟨y0, hy0⟩) j), fun j x => of (Zn x j), KC ∪ Z2,
    { lF := D.lF, pos := D.pos, cor := D.cor, rel := D.rel, pF := D.pF, rF := D.rF, rp := D.rp, kF := D.kF, k0 := D.k0, cK := D.cK, sK := D.sK, mK := D.mK
      hG := fun j a b => by rw [csG_eq (basic_dn E H)]; exact Zd j a b
      h1 := fun x => by ext a b; exact ((hp _ (hW _)).2.2 _ (q01 x.1).1 (q01 x.1).2).2 a b
      hs := fun j y => ?_
      he := fun j y => ?_
      cQ := cC.union Z2c
      sQ := ?_
      mQ := fun x => ?_ }⟩
  · have : zH (0, y) = zH (0, ⟨y0, hy0⟩) := by funext j a b; show Ho j (0, y) a b = Ho j (0, _) a b; rw [u5, u5]
    show of (h _ (zH (PT4.Jk.ph0 0, y)) j) = of (h _ (zH (PT4.Jk.ph0 0, _)) j)
    rw [PT4.Jk.ph0_0, this]
  · show of (h (1 - (PT4.Jk.ph1 1 : ℝ)) (zH (PT4.Jk.ph0 1, y)) j) = _
    rw [PT4.Jk.ph0_1, PT4.Jk.ph1_1, Set.Icc.coe_one, sub_self, (hp _ (hW _)).1]
    exact u6 j y
  · rintro z (hz | ⟨x, rfl⟩)
    exacts [(sC hz).1, ((hp _ (aW x.2)).2.2 _ x.1.2.1 x.1.2.2).1]
  · show Zn x ∈ KC ∪ Z2
    rcases PT4.Jk.ph_or x.1 with t | t
    · left
      show h (1 - (PT4.Jk.ph1 x.1 : ℝ)) _ ∈ KC
      rw [t, Set.Icc.coe_zero, sub_zero]; exact (hp _ (hW _)).2.1
    · right
      refine ⟨(unitInterval.symm (PT4.Jk.ph1 x.1), nf x.2), ?_⟩
      show h (1 - (PT4.Jk.ph1 x.1 : ℝ)) (zK (nf x.2)) = h (1 - (PT4.Jk.ph1 x.1 : ℝ)) (zH (PT4.Jk.ph0 x.1, x.2))
      rw [t, z1]

/-- **THE FORM OF THE TEXT**, no hypothesis -/
theorem ifBT : IfBT := fun s _ E H ne J _ j0 V _ L g J2 gr fac D => ifB s E H ne J j0 V L g J2 gr fac (bnd_of ne J2 fac D)

variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {g : Basic E H → ∀ j, V j → EV 5}

/-- **THE EXACT THEOREM FOR BOUNDED FAMILIES**, any non-empty basic set S, no hypothesis: realized if and only if the joint frame map is null-homotopic -/
theorem bnd_iff (ne : (Basic E H).Nonempty) (j0 : J) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v a, Reg E H fun y => g y j v a) (fac : ∀ y j, Fac3 (L j) (g y j)) (D : BndG L g) : RealizedM E H L g ↔ NullFrMG j0 L g :=
  ⟨PT4.Jk.onlyIfM s E H ne J j0 V L g J2 gr fac fun y => (sysM_iff J2 (fac y)).2 (sys_G J2 D y), fun N => ifBT s E H ne J j0 V L g J2 gr fac (bndT_of ne J2 (fun j v a => .reg (gr j v a)) fac D N)⟩

end PT4.JrT
