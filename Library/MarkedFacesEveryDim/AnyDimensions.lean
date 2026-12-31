/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.CompletedFrames

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Marked faces of any dimensions: the theorem `PT4.De.theoremB` for every D ≥ 3, d = D + 1.

"Only if" (`onlyIfB`): over the model the lists of the marked faces of the polytopes are regular; forms that are 0 exactly on the faces exist in the class; the walk of the pairs (point; frame) of `Library/MarkedFacesEveryDim/JointWalk.lean`
joins their frames to one constant list.

"If" (`famB_of`, `theoremB_fan`).
(0) `face_tab`. Let h be a form >= 0 on the vertices of a polytope cone and z the sum of the vertices with h = 0. Let w be on all facets that contain these vertices. Then for large N all facet forms are >= 0 at N z - x_w, so it is a combination of vertices with coefficients >= 0; h gives -h(x_w) >= 0, so h(x_w) = 0. `face_sub`: for a face with the form a and a form q >= 0 on the vertices of the face take h = N a + q.
(1) `ExtF.res`. Let the marked facets have the vertices g_j and p_j. Mark only the vertices g_j. They are the vertices of a face, because V_j is in the face list of (g_j, p_j) (`face_sub`). (*) for the new marks: let f be a facet and sum b_w x_w = 0 a dependency of vertices of f. If w is in no marked facet, then b_w = 0 by the old (*). Let w be the name of p_(j,n) with b_w /= 0. By the old (*) f has vertices of the marked facet j only, so the sum is a dependency of the list (g_j, p_j). The form that is 0 on all vectors of this list but p_(j,n) gives b_w = 0.
(2) `famB_of`. Go to a closed model S1. By `new_bodies` there are continuous semialgebraic vectors p_j such that the lists (g_j, p_j) are facet lists with the condition of the theorem on marked facets. FanA takes such lists; it gives one family with them as marked facets, and (*). By (1) it is a family with the lists g_j and (*). The vertices p_j are now unmarked, so `ext_model` moves them to regular functions over a model, with all other unmarked vertices. The lists g_j do not move.

The end (`theoremB`): `theoremB_fan` with the family of cones `fanAll` and `onlyIfB`.

Notes on the statements. `theoremB` is stated for all families g, regular or not, on a non-empty basic set: g is realized over a model as marked faces with the face lists L_j and the dimensions dm j if and only if there is a regular family on a model with the same joint classes that has the condition `NMixD`. `MarkedFacets/JointFaces.lean` gives it in the words of the paper. In `famB_of` and `theoremB_fan` the family of cones `FanA D` is a hypothesis; `theoremB` proves it with `fanAll`. No published theorem is used as a hypothesis.

=== STATEMENTS
* `onlyIfB`: the half "only if"
* `face_tab`, `face_sub`: faces of polytope cones
* `ExtF.res`: a family with marked facets as a family with marked faces of these facets
* `famB_of`: the half "if" from the family of cones
* `theoremB`: the theorem
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PT4.Dw
open PT4.Dm PT4.Dma.C1 PT4.Noc
open PT4.Ari (Basic)
open PT4.GConv (Vf rk vf_empty isFace_vf rk_univ rk_fac)
open PT4.Mx (CrnX)
open PT4.Jc
open PT4.Jl (CV mem_congr cls_one cls_zero)
open PT4.Jk (KCls bc bc_cdt cdt_kcls)
open PT4.Jc (basic_dn)
open PT4.Jf (cd_cls cd_pullD symm_cd)
open PT4.Jf (CsF CsG csF_eq csG_eq)
open PT4.Fp (Reg)
open PT4Fin (Eh hom)
open PT4.Coo (Jd jd_ve vf_ve)

/-- **"ONLY IF" OF THEOREM B**, every D >= 3, marked faces of any dimensions -/
theorem onlyIfB {D : ℕ} (hD : 3 ≤ D) : OnlyIfB D := by
  intro s _ E H hne J _ V _ L dm g J2 R
  obtain ⟨U, fU, Q, e, s1, f1, E1, H1, θ, mo, q1, q2, q3, q4, q5, q7⟩ := R
  have : Nonempty (Basic E1 H1) := ⟨θ.symm ⟨_, hne.some_mem⟩⟩
  let y0 : Basic E1 H1 := Classical.arbitrary _
  have hF : FunCls (CD (Basic E1 H1)) := cd_cls _
  have cx : ∀ u, CV (CD (Basic E1 H1)) fun z => ve (Q (θ z) u) := fun u => ve_cls hF fun i => expl_cd (.reg (q1 u i))
  have hC : ∀ y y' Z, PU6.IsFace (Q (θ y)) Z ↔ PU6.IsFace (Q (θ y')) Z := fun y y' => comb_iff (q3 _ _)
  have K : ∀ y j, FacA (dm j) (L j) fun a => ve (Q (θ y) (e j a)) := fun y j =>
    facA_of (q2 _) ((q4 (θ y)).inj j) ((q4 _).fac j) ((q4 _).rk j) (q5 _ j) Jd (k := fun _ => 1) fun a => ⟨one_pos, by rw [one_smul]; exact jd_ve _ _⟩
  choose l l1 l2 using fun j => form_clsD hF cx (fun y => q2 _) hC (Z0 := Set.range (e j)) fun y => (q4 (θ y)).fac j
  choose v hv using fun j => crn_exD (K y0 j)
  refine ⟨s1, f1, E1, H1, θ, fun y j a => ve (Q (θ y) (e j a)), mo, fun j a i => ?_, fun y => ?_, K, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨1, 1, fun y => ⟨by simp [PT4.Ari.ev], by show (1 : ℝ) = _; simp [PT4.Ari.ev]⟩⟩
    · exact q1 _ i
  · obtain ⟨Θ, -, t1, t2⟩ := q7 (θ y)
    let w : PT4.G.Real (Q (θ y)) := ⟨Q (θ y), q2 _, q3 _ _⟩
    have := t2 w
    rw [(t1 w (θ y)).2 (PT4.G.proj_refl _)] at this
    obtain ⟨T, k, a⟩ := this
    exact ⟨Jd.symm.trans T, k, fun j v => ⟨(a j v).1, by
      show T (Jd.symm (ve (Q (θ y) (e j v)))) = _
      rw [← jd_ve, LinearEquiv.symm_apply_apply]; exact (a j v).2⟩⟩
  · rw [csF_eq (basic_dn _ _), csG_eq (basic_dn _ _)]
    refine ⟨l, v, l1, fun y => ⟨fun j a => ((l2 j y).z _).2 ⟨a, rfl⟩, fun i j ij a => lt_of_le_of_ne ((l2 i y).nn _) fun q => ?_⟩, hv, ?_⟩
    · obtain ⟨b, hb⟩ := ((l2 i y).z _).1 q.symm
      exact (q4 (θ y)).dis i j ij b a hb
    · have key := core_Q hD J2 (cdt_kcls (Basic E1 H1)) (Q := fun y => Q (θ y)) (fun u => by rw [bc_cdt]; exact cx u) (fun y => q2 _) hC (fun y => q4 _) (l := l) (fun j => by rw [bc_cdt]; exact l1 j) (fun y j => l2 j y) (fun y j => q5 _ j) hv
      rw [bc_cdt] at key; exact key

end PT4.Dw

namespace PT4.Dg
open PT4.Ari
open PT4.Dm PT4.Jf
open PT4.Fp (Reg)
open PT4.Jl (Fam)
open PT4.Jc (IsModel Expl)
open PT4.Noc (FacA)
open PT4.Dw
open PT4Fin (Eh hom)

variable {D : ℕ} {J : Type} {V : J → Type}

/-- a list that is the vertex set of a polytope is not empty -/

def FamB (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (dm : J → ℕ) (g : Basic E H → ∀ j, V j → EV (D + 2)), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, FacA (dm j) (L j) (g y j)) → NMixD (CsF (Basic E H)) (CsG (Basic E H)) L dm g →
  ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H) (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : Basic E' H' → W → EV (D + 2)) (l : Basic E' H' → Φ → EV (D + 2)) (Z : Φ → W → Prop) (e : ∀ j, V j → W),
    IsModel E H E' H' θ ∧ MFam {f | Expl E' H' f} (fun y => g (θ y)) x l Z e

/-- the theorem from the families and the half "only if" -/
theorem theoremB_of (hD : 3 ≤ D) (h : FamB D) (o : OnlyIfB D) : TheoremB D := fun s _ E H ne J _ V _ L dm g J2 =>
  ⟨o s E H ne J V L dm g J2, fun ⟨s1, _, E1, H1, θ1, g', h1, gr, hg, hL, hN⟩ => by
    obtain ⟨s', _, E', H', θ, W, Φ, _, _, x, l, Z, e, hθ, X⟩ := h s1 E1 H1 ⟨_, (θ1.symm ⟨_, ne.some_mem⟩).2⟩ J V L dm g' J2 gr hL hN
    exact real_expl hD J2 ne (PT4.Jm.isM_trans h1 hθ) (fun y => hL _) (fun y => hg _) X⟩

end PT4.Dg

namespace PT4.Dx
open PT4.Ari
open PT4.Dm PT4.Jl PT4.Fp PT4.Jf PT4.Dg PT4.Dw
open PT4.Jc (FunCls IsModel Expl basic_dn CD CDT cd_pull expl_cd)
open PT4.Fac (On sumT)
open PT4.Noc (FacA)

variable {D : ℕ}

/-- the zeros of a form that is >= 0 on a polytope cone are the vertices of a face -/
theorem face_tab {n : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop} (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {h : EV n} (h0 : ∀ w, 0 ≤ h ⬝ᵥ x w) : ∃ T : Set Φ, ∀ w, On Z T w ↔ h ⬝ᵥ x w = 0 := by
  classical
  refine ⟨{f | ∀ u, h ⬝ᵥ x u = 0 → Z f u}, fun w => ⟨fun k => ?_, fun k f hf => hf w k⟩⟩
  let z := ∑ u ∈ Finset.univ.filter fun u => h ⬝ᵥ x u = 0, x u
  have hz : h ⬝ᵥ z = 0 := by rw [dotProduct_sum]; exact Finset.sum_eq_zero fun u hu => (Finset.mem_filter.1 hu).2
  have b0 : ∀ f, 0 ≤ l f ⬝ᵥ z := fun f => by rw [dotProduct_sum]; exact Finset.sum_nonneg fun u _ => P.nn f u
  have bz : ∀ f, l f ⬝ᵥ z = 0 → l f ⬝ᵥ x w = 0 := fun f hf => by
    rw [dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg fun u _ => P.nn f u] at hf
    exact (tb f w).2 (k f fun u hu => (tb f u).1 (hf u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)))
  let N := 1 + ∑ f, l f ⬝ᵥ x w * (l f ⬝ᵥ z)⁻¹
  have t0 : ∀ f, 0 ≤ l f ⬝ᵥ x w * (l f ⬝ᵥ z)⁻¹ := fun f => mul_nonneg (P.nn f w) (inv_nonneg.2 (b0 f))
  have N0 : 0 < N := by have := Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => t0 f; show 0 < 1 + _; linarith
  obtain ⟨c, c0, hc⟩ := P.comp (N • z - x w) fun f => by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    rcases (b0 f).eq_or_lt with q | q
    · rw [← q, bz f q.symm, mul_zero]
    · have := Finset.single_le_sum (f := fun f => l f ⬝ᵥ x w * (l f ⬝ᵥ z)⁻¹) (fun f _ => t0 f) (Finset.mem_univ f)
      calc l f ⬝ᵥ x w = l f ⬝ᵥ x w * (l f ⬝ᵥ z)⁻¹ * (l f ⬝ᵥ z) := by field_simp
        _ ≤ N * (l f ⬝ᵥ z) := mul_le_mul_of_nonneg_right (this.trans (by show _ ≤ 1 + _; linarith)) q.le
  have e := congrArg (h ⬝ᵥ ·) hc
  simp only [dotProduct_sub, dotProduct_smul, hz, smul_zero, zero_sub, dotProduct_sum, smul_eq_mul] at e
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (c0 i) (h0 i)
  exact le_antisymm (by linarith) (h0 w)

/-- a face of a face is a face -/
theorem face_sub {n : ℕ} {W Φ U : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop} (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {e : U → W} {T0 : Set Φ} (hT : ∀ w, On Z T0 w ↔ ∃ u, w = e u)
    {q : EV n} (q0 : ∀ u, 0 ≤ q ⬝ᵥ x (e u)) : ∃ T : Set Φ, ∀ w, On Z T w ↔ ∃ u, w = e u ∧ q ⬝ᵥ x (e u) = 0 := by
  classical
  obtain ⟨a, ha⟩ := sumT P tb T0
  let N := 1 + ∑ w, |q ⬝ᵥ x w| * (a ⬝ᵥ x w)⁻¹
  have t0 : ∀ w, 0 ≤ |q ⬝ᵥ x w| * (a ⬝ᵥ x w)⁻¹ := fun w => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (ha w).1)
  have off : ∀ w, a ⬝ᵥ x w ≠ 0 → 0 < (N • a + q) ⬝ᵥ x w := fun w hw => by
    have p := lt_of_le_of_ne (ha w).1 hw.symm
    have := Finset.single_le_sum (f := fun w => |q ⬝ᵥ x w| * (a ⬝ᵥ x w)⁻¹) (fun w _ => t0 w) (Finset.mem_univ w)
    have h1 : (1 + |q ⬝ᵥ x w| * (a ⬝ᵥ x w)⁻¹) * (a ⬝ᵥ x w) ≤ N * (a ⬝ᵥ x w) := mul_le_mul_of_nonneg_right (by show _ ≤ 1 + _; linarith) p.le
    have h2 : (1 + |q ⬝ᵥ x w| * (a ⬝ᵥ x w)⁻¹) * (a ⬝ᵥ x w) = a ⬝ᵥ x w + |q ⬝ᵥ x w| := by field_simp
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have := neg_abs_le (q ⬝ᵥ x w); linarith
  have on : ∀ u, (N • a + q) ⬝ᵥ x (e u) = q ⬝ᵥ x (e u) := fun u => by
    rw [add_dotProduct, smul_dotProduct, (ha _).2.2 ((hT _).2 ⟨u, rfl⟩), smul_zero, zero_add]
  obtain ⟨T, h⟩ := face_tab P tb (h := N • a + q) fun w => by
    by_cases hw : a ⬝ᵥ x w = 0
    · obtain ⟨u, rfl⟩ := (hT w).1 ((ha w).2.1 hw); rw [on]; exact q0 u
    · exact (off w hw).le
  refine ⟨T, fun w => (h w).trans ⟨fun k => ?_, ?_⟩⟩
  · obtain ⟨u, rfl⟩ := (hT w).1 ((ha w).2.1 (by by_contra hw; exact (off w hw).ne' k))
    exact ⟨u, rfl, by rw [← on]; exact k⟩
  · rintro ⟨u, rfl, k⟩; rw [on]; exact k

/-- **SMALLER MARKED FACES** -/
theorem ExtF.res {S : Type} [Nonempty S] {F : Set (S → ℝ)} {J : Type} {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {dm : J → ℕ} {g : S → ∀ j, V j → EV (D + 2)} {p : S → ∀ j, PT4.Noc.Xt D (dm j) → EV (D + 2)}
    (hu : ∀ j, Set.univ ∈ L j) (K : ∀ y j, FacA D (PT4.Mx.Lx (L j)) (Sum.elim (g y j) (p y j))) (X : ExtF F fun y j => Sum.elim (g y j) (p y j)) : ExtF F g := by
  classical
  obtain ⟨W, Φ, _, _, x, m, Z, e, Q, St⟩ := X
  obtain ⟨y0⟩ := ‹Nonempty S›
  refine ⟨W, Φ, inferInstance, inferInstance, x, m, Z, fun j v => e j (.inl v), ⟨Q.fam, fun y j v => Q.ex y j _, fun j => (Q.inj j).comp Sum.inl_injective, fun j => ?_, fun f i j v v' => Q.one f i j _ _⟩, fun f => ⟨fun i j v v' => Q.one f i j _ _, fun y b b1 b2 w hw => ?_⟩⟩
  · obtain ⟨T0, hT⟩ := Q.fac j
    obtain ⟨q, q1, q2⟩ := ((K y0 j).ls (Set.range Sum.inl)).2 (by show Sum.inl ⁻¹' _ ∈ L j; rw [Set.preimage_range]; exact hu j)
    have ex : ∀ u, x y0 (e j u) = Sum.elim (g y0 j) (p y0 j) u := Q.ex y0 j
    obtain ⟨T, h⟩ := face_sub (Q.fam.pol y0) (Q.fam.tab y0) hT (q := q) fun u => by
      rw [ex]; by_cases r : u ∈ Set.range Sum.inl
      · exact (q1 u r).ge
      · exact (q2 u r).le
    refine ⟨T, fun w => (h w).trans ⟨?_, ?_⟩⟩
    · rintro ⟨u, rfl, k⟩
      rw [ex] at k
      by_cases r : u ∈ Set.range Sum.inl
      · obtain ⟨v, rfl⟩ := r; exact ⟨v, rfl⟩
      · exact ((q2 u r).ne' k).elim
    · rintro ⟨v, rfl⟩; exact ⟨_, rfl, by rw [ex]; exact q1 _ ⟨v, rfl⟩⟩
  · by_cases h : ∃ j v, w = e j v
    · obtain ⟨j, v, rfl⟩ := h
      rcases v with v | n
      · exact (hw j v rfl).elim
      · by_contra b0
        have zf := b1 _ b0
        have out : ∀ w', w' ∉ Finset.univ.image (e j) → b w' • x y w' = 0 := fun w' h => by
          by_cases q : ∃ i u, w' = e i u
          · obtain ⟨i, u, rfl⟩ := q
            by_contra r
            obtain rfl := Q.one f i j _ _ (b1 _ fun z => r (by rw [z, zero_smul])) zf
            exact h (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · rw [(St f).2 y b b1 b2 w' fun i u z => q ⟨i, u, z⟩, zero_smul]
        have s1 : ∑ u, b (e j u) • Sum.elim (g y j) (p y j) u = 0 := by
          rw [← b2, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (e j))) fun w' _ h => out w' h, Finset.sum_image fun a _ b _ h => Q.inj j h]
          exact Finset.sum_congr rfl fun u _ => by rw [Q.ex y j u]
        exact b0 (body_ind (hu j) (K y j) (b := fun u => b (e j u)) s1 n)
    · exact (St f).2 y b b1 b2 w fun j v q => h ⟨j, v, q⟩

section
variable {s s' : Type} [Fintype s] [Fintype s'] {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)}
variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {dm : J → ℕ}

/-- the condition (N) goes up to a model -/
theorem nmixD_model {θ : Basic E' H' ≃ₜ Basic E H} (hθ : IsModel E H E' H' θ) {g : Basic E H → ∀ j, V j → EV (D + 2)} (N : NMixD (CsF (Basic E H)) (CsG (Basic E H)) L dm g) : NMixD (CsF (Basic E' H')) (CsG (Basic E' H')) L dm fun y => g (θ y) := by
  rw [csF_eq (basic_dn _ _), csG_eq (basic_dn _ _)] at N ⊢
  obtain ⟨l, v, h1, h2, h3, r, A, a1, a2, a3, a4, K, Ho, k1, k2, k3, k4⟩ := N
  exact ⟨fun j y => l j (θ y), v, fun j i => cd_pull θ.continuous hθ (h1 j i), fun y => h2 _, h3, fun y => r (θ y), fun j y => A j (θ y), fun k a => cd_pull θ.continuous hθ (a1 k a), fun y => a2 _, fun y => a3 _, fun y => a4 _,
    K, fun j z => Ho j (z.1, θ z.2), fun j a n => cdt_pull θ.continuous hθ (k1 j a n), fun z => k2 _, fun j y => k3 _ _, fun j y => k4 _ _⟩
end

/-- **ROW m**: marked faces of any dimensions -/
theorem famB_of (X : FanA D) : FamB D := by
  intro s _ E H ne J _ V _ L dm g J2 gr hL N
  obtain ⟨s1, _, E1, H1, θ1, cl, h1, -⟩ := PT4.Jm.modelEx s E H 0 (fun _ _ => 0) fun i => i.elim0
  have ne1 : (Basic E1 H1).Nonempty := ⟨_, (θ1.symm ⟨_, ne.some_mem⟩).2⟩
  have nn : Nonempty (Basic E1 H1) := ne1.to_subtype
  have gr1 : ∀ j v a, Reg E1 H1 fun y => g (θ1 y) j v a := fun j v a => PT4.Jm.pullM h1 (gr j v a)
  have gc : ∀ j v, CV (CD (Basic E1 H1)) fun y => g (θ1 y) j v := fun j v a => expl_cd (.reg (gr1 j v a))
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have N1 := nmixD_model h1 N
  rw [csF_eq (basic_dn _ _), csG_eq (basic_dn _ _)] at N1
  obtain ⟨p, pc, pK, pN⟩ := new_bodies (basic_dn E1 H1) J2 j0 gc (fun y j => hL (θ1 y) j) N1
  rw [← csF_eq (basic_dn _ _), ← csG_eq (basic_dn _ _)] at pN
  obtain ⟨l, -, -, Y⟩ := X s1 E1 H1 ne1 cl J j0 (fun j => V j ⊕ PT4.Noc.Xt D (dm j)) (fun j => PT4.Mx.Lx (L j)) (fun y j => Sum.elim (g (θ1 y) j) (p y j)) J2 (fun j u => by rcases u with u | n; exacts [gc j u, pc j n]) pK pN
  have Y' := (ExtF.of Y).res (fun j => PT4.Noc.univ_mem (hL (θ1 (Classical.arbitrary _)) j)) pK
  obtain ⟨s2, _, E2, H2, θ2, W, Φ, _, _, x', l', Z, e, h2, M⟩ := ext_model cl gr1 Y'
  exact ⟨s2, inferInstance, E2, H2, θ2.trans θ1, W, Φ, inferInstance, inferInstance, x', l', Z, e, PT4.Jm.isM_trans h1 h2, M⟩

/-- Theorem B from the family of cones (`FanA`) and the half "only if" -/
theorem theoremB_fan (hD : 3 ≤ D) (X : FanA D) (o : OnlyIfB D) : TheoremB D := theoremB_of hD (famB_of X) o

end PT4.Dx

namespace PT4.De
open PT4.Dw

/-- **THEOREM B**, every D >= 3: marked faces of any dimensions -/
theorem theoremB {D : ℕ} (hD : 3 ≤ D) : TheoremB D := PT4.Dx.theoremB_fan hD (fanAll (by omega)) (onlyIfB hD)

end PT4.De
