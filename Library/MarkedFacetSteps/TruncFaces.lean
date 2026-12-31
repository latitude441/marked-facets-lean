/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.Triangles
public import Library.TwoPolygonsJoint.Defs
public import Library.TwoFacesMeeting.Tops
public import Library.FacetEveryDimension.Triang
public import Library.MarkedFacesEveryDim.FirstSegment
public import Library.MarkedFacesEveryDim.UnmarkedConnected
public import Library.CutLemma.ConstantTables
public import Library.TwoFacesMeeting.Forms
public import Library.TwoFacesMeeting.Quotient

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `Zf`: The vertices on the facet f. `Fa`: a face, given by its set of vertices: the vertices on all facets of a set s of facets (s empty: the whole polytope). `mA`: The marked vertices, |𝒜|. `InA`: τ is a face of a marked facet (τ ∈ 𝒜, for a non-empty face τ). `al`: α_τ, the sum of the forms of the facets that contain τ. `Nm`: The names of the forms of X': the proper non-empty faces that are not in 𝒜, and the marked facets. `Flg`: The complete flags φ 1 < φ 2 < ... < φ (D + 1) of non-empty proper faces with φ 1 ∉ 𝒜; φ r is the face of dimension r - 1; φ 0 = ∅ and φ r is the whole polytope for r > D + 1. `Vx`: The names of the vertices of X': the marked vertices and the flags. `Tb`: The table of X'. `Wf`: The forms of X': W_τ = α_τ - e(rank of τ) α_(τ ∩ |𝒜|), and l_F for the marked facets F.

=== STATEMENTS
* fac_le : a facet is not in another facet
* in_fac : a proper face lies in a facet
* flg_fl : The flags of this file are the complete flags of the library
* flag2 : a flag through two faces, one in the other
* nbr : Each flag has a neighbour at each place
-/

/-! # Marked facet steps: trunc faces

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option autoImplicit false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.unnecessarySimpa false

namespace PL.M6.Trunc

open PT4.Dm

open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty cover diamond rk_mono)

open PT4.Mk (Cov inter_face eq_of_rk coatom dec)

open PT4.Au (Fl Adj)

open PT4.Fac (fcv)

theorem sdt {n : ℕ} {ι : Type} [Fintype ι] (r : EV n) (b : ι → ℝ) (x : ι → EV n) : r ⬝ᵥ ∑ v, b v • x v = ∑ v, b v * (r ⬝ᵥ x v) := by
  rw [dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, smul_eq_mul]

section table

variable {V Φ : Type}

/-- the vertices on the facet f -/
def Zf (T : Φ → V → Prop) (f : Φ) : Set V := {v | T f v}

/-- a face, given by its set of vertices: the vertices on all facets of a set s of facets (s empty: the whole polytope) -/
def Fa (T : Φ → V → Prop) (τ : Set V) : Prop := ∃ s : Set Φ, τ = {v | ∀ f ∈ s, T f v}

/-- the marked vertices, |𝒜| -/
def mA (T : Φ → V → Prop) (Mk : Set Φ) : Set V := {v | ∃ f ∈ Mk, T f v}

/-- τ is a face of a marked facet (τ ∈ 𝒜, for a non-empty face τ) -/
def InA (T : Φ → V → Prop) (Mk : Set Φ) (τ : Set V) : Prop := ∃ f ∈ Mk, τ ⊆ Zf T f

open Classical in
/-- α_τ, the sum of the forms of the facets that contain τ -/
noncomputable def al [Fintype Φ] {n : ℕ} (T : Φ → V → Prop) (l : Φ → EV n) (τ : Set V) : EV n := ∑ f, if τ ⊆ Zf T f then l f else 0

/-- the names of the forms of X': the proper non-empty faces that are not in 𝒜, and the marked facets -/
abbrev Nm (T : Φ → V → Prop) (Mk : Set Φ) : Type := {τ : Set V // Fa T τ ∧ τ.Nonempty ∧ τ ≠ Set.univ ∧ ¬ InA T Mk τ} ⊕ {f : Φ // f ∈ Mk}

/-- the complete flags φ 1 < φ 2 < ... < φ (D + 1) of non-empty proper faces with φ 1 ∉ 𝒜; φ r is the face of dimension r - 1; φ 0 = ∅ and φ r is the whole polytope for r > D + 1 -/
abbrev Flg (T : Φ → V → Prop) (Mk : Set Φ) (D : ℕ) : Type := {φ : ℕ → Set V // φ 0 = ∅ ∧ (∀ i, i < D + 2 → Fa T (φ i) ∧ φ i ⊂ φ (i + 1)) ∧ (∀ i, D + 2 ≤ i → φ i = Set.univ) ∧ ¬ InA T Mk (φ 1)}

/-- the names of the vertices of X': the marked vertices and the flags -/
abbrev Vx (T : Φ → V → Prop) (Mk : Set Φ) (D : ℕ) : Type := {v : V // v ∈ mA T Mk} ⊕ Flg T Mk D

/-- the table of X' -/
def Tb (T : Φ → V → Prop) (Mk : Set Φ) (D : ℕ) : Nm T Mk → Vx T Mk D → Prop
  | .inl ρ, .inl a => a.1 ∈ ρ.1
  | .inl ρ, .inr φ => ∃ i, 1 ≤ i ∧ i ≤ D + 1 ∧ φ.1 i = ρ.1
  | .inr f, .inl a => T f.1 a.1
  | .inr _, .inr _ => False

/-- the forms of X': W_τ = α_τ - e(rank of τ) α_(τ ∩ |𝒜|), and l_F for the marked facets F -/
noncomputable def Wf [Fintype Φ] {n : ℕ} (T : Φ → V → Prop) (Mk : Set Φ) (l : Φ → EV n) (r : Set V → ℕ) (e : ℕ → ℝ) : Nm T Mk → EV n
  | .inl ρ => al T l ρ.1 - e (r ρ.1) • al T l (ρ.1 ∩ mA T Mk)
  | .inr f => l f.1

end table

section one

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ}

theorem fa_vf (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (τ : Set V) : Fa T τ ↔ Vf x τ := by
  constructor
  · rintro ⟨s, rfl⟩
    refine fcv.2 ?_
    classical
    have ev : ∀ v, (∑ A, if A ∈ s then l A else 0) ⬝ᵥ x v = ∑ A, if A ∈ s then l A ⬝ᵥ x v else 0 := fun v => by
      rw [sum_dotProduct]; exact Finset.sum_congr rfl fun A _ => by split_ifs; exacts [rfl, zero_dotProduct _]
    refine ⟨∑ A, if A ∈ s then l A else 0, fun v hv => ?_, fun v hv => ?_⟩
    · rw [ev]; exact Finset.sum_eq_zero fun A _ => by split_ifs with q; exacts [(tb A v).2 (hv A q), rfl]
    · rw [ev]
      simp only [Set.mem_ofPred_eq, not_forall] at hv
      obtain ⟨A, hA, h⟩ := hv
      refine Finset.sum_pos' (fun A _ => by split_ifs; exacts [P.nn A v, le_rfl]) ⟨A, Finset.mem_univ _, ?_⟩
      rw [if_pos hA]; exact lt_of_le_of_ne (P.nn A v) fun q => h ((tb A v).1 q.symm)
  · intro h
    obtain ⟨r, r0, r1⟩ := fcv.1 h
    have rn : ∀ v, 0 ≤ r ⬝ᵥ x v := fun v => by
      by_cases h : v ∈ τ
      · exact (r0 v h).ge
      · exact (r1 v h).le
    obtain ⟨b, b0, hb⟩ := (PT4.Jl.Pol.sw P).comp r fun v => by rw [dotProduct_comm]; exact rn v
    have ev : ∀ v, r ⬝ᵥ x v = ∑ A, b A * (l A ⬝ᵥ x v) := fun v => by
      rw [hb, sum_dotProduct]; exact Finset.sum_congr rfl fun A _ => by rw [smul_dotProduct, smul_eq_mul]
    refine ⟨{A | ∀ v ∈ τ, T A v}, Set.Subset.antisymm (fun v hv A hA => hA v hv) fun v hv => ?_⟩
    by_contra h
    have p := r1 v h
    rw [ev, Finset.sum_eq_zero fun A _ => ?_] at p
    · exact lt_irrefl _ p
    · by_cases q : b A = 0
      · rw [q, zero_mul]
      · rw [(tb A v).2 (hv A fun w hw => (tb A w).1 ?_), mul_zero]
        have := r0 w hw
        rw [ev] at this
        exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun A _ => mul_nonneg (b0 A) (P.nn A w)).1 this A (Finset.mem_univ A))).resolve_left q

/-! ### The lattice -/
theorem ru (P : Pol x l) : rk x Set.univ = D + 2 := by
  unfold rk; rw [Set.image_univ, PT4.Ca.pol_span P, finrank_top, finrank_fin_fun]

theorem v0 (P : Pol x l) : Vf x ∅ := by
  obtain ⟨r, hr⟩ := P.pos
  exact fcv.2 ⟨r, fun v h => h.elim, fun v _ => hr v⟩

theorem v1 (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (v : V) : Vf x {v} ∧ rk x {v} = 1 := by
  have h : Vf x {v} := (fa_vf P tb _).1 ⟨{f | T f v}, by
    ext w; constructor
    · rintro rfl f hf; exact hf
    · intro h
      obtain ⟨c, hc⟩ := P.kv v (x w) fun f hf => (tb f w).2 (h f ((tb f v).1 hf))
      exact P.iv v w c hc⟩
  refine ⟨h, le_antisymm ?_ (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (face_rk_lt (v0 P) (lt_of_le_of_ne (Set.empty_subset _) (Set.singleton_ne_empty v).symm))))⟩
  unfold rk; rw [Set.image_singleton]; exact (finrank_span_le_card _).trans (by simp)

theorem vfac (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (f : Φ) : Vf x (Zf T f) := (fa_vf P tb _).1 ⟨{f}, by ext v; simp [Zf]⟩

theorem fac_ne (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (f : Φ) : Zf T f ≠ Set.univ := fun q => by
  obtain ⟨v, hv⟩ := P.nz f
  have : v ∈ Zf T f := by rw [q]; trivial
  exact hv.ne' ((tb f v).2 this)

/-- a facet is not in another facet -/
theorem fac_le (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) {f g : Φ} (h : Zf T f ⊆ Zf T g) : g = f := by
  obtain ⟨c, hc⟩ := P.kf f (l g) fun v hv => (tb g v).2 (h ((tb f v).1 hv))
  exact P.jf f g c hc

theorem rfac (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (f : Φ) : rk x (Zf T f) = D + 1 := by
  have h1 := face_rk_lt (vfac P tb f) (lt_of_le_of_ne (Set.subset_univ _) (fac_ne P tb f))
  rw [ru P] at h1
  by_contra q
  obtain ⟨z, hz⟩ : ∃ z : EV (D + 2), (∀ v, T f v → z ⬝ᵥ x v = 0) ∧ ∀ c : ℝ, z ≠ c • l f := by
    -- a second form that is zero on the facet
    obtain ⟨H, h2, h3⟩ := PT4.GConv.between (vfac P tb f) (vf_univ x) (lt_of_le_of_ne (Set.subset_univ _) (fac_ne P tb f)) (by rw [ru P]; omega)
    obtain ⟨r, r0, r1⟩ := fcv.1 h2
    refine ⟨r, fun v hv => r0 v (h3.1.1 hv), fun c e => ?_⟩
    obtain ⟨v, hv, hv'⟩ := Set.exists_of_ssubset h3.1
    obtain ⟨w, -, hw⟩ := Set.exists_of_ssubset h3.2
    have a := r0 v hv
    have b := r1 w hw
    rw [e, smul_dotProduct, smul_eq_mul] at a b
    rcases mul_eq_zero.1 a with q | q
    · rw [q, zero_mul] at b; exact lt_irrefl _ b
    · exact hv' ((tb f v).1 q)
  obtain ⟨c, hc⟩ := P.kf f z fun v hv => hz.1 v ((tb f v).1 hv)
  exact hz.2 c hc

/-- a proper face lies in a facet -/
theorem in_fac (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) {τ : Set V} (h : Fa T τ) {v : V} (hv : v ∉ τ) : ∃ f, τ ⊆ Zf T f ∧ v ∉ Zf T f := by
  obtain ⟨s, rfl⟩ := h
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨f, hf, h⟩ := hv
  exact ⟨f, fun w hw => hw f hf, h⟩

/-- the flags of this file are the complete flags of the library -/
theorem flg_fl (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (φ : Flg T Mk D) : Fl x (D + 2) φ.1 :=
  PT4.Dw.chn (ru P) (fun i hi => ⟨(fa_vf P tb _).1 (φ.2.2.1 i hi).1, (φ.2.2.1 i hi).2⟩) φ.2.2.2.1

def ofFl (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) {f : ℕ → Set V} (h : Fl x (D + 2) f) (n : ¬ InA T Mk (f 1)) : Flg T Mk D :=
  ⟨f, h.zero (v0 P) (ru P), fun i hi => ⟨(fa_vf P tb _).2 (h.1 i hi).1, (h.1 i hi).2.1⟩, h.2, n⟩

theorem fl_mono {f : ℕ → Set V} (h : Fl x (D + 2) f) {i j : ℕ} (ij : i ≤ j) : f i ⊆ f j := by
  induction j, ij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih =>
    by_cases q : j < D + 2
    · exact ih.trans (h.1 j q).2.1.1
    · rw [h.2 (j + 1) (by omega)]; exact Set.subset_univ _

/-- a flag through two faces, one in the other -/
theorem flag2 (P : Pol x l) {A B : Set V} (hA : Vf x A) (hB : Vf x B) (h : A ⊆ B) : ∃ f, Fl x (D + 2) f ∧ f (rk x A) = A ∧ f (rk x B) = B := by
  classical
  have rl := rk_mono (x := x) h
  have rB : rk x B ≤ D + 2 := (rk_mono (Set.subset_univ _)).trans (ru P).le
  obtain ⟨g, g1, g2⟩ := PT4.Au.chain (v0 P) _ A hA rfl
  obtain ⟨p, p0, p1, p2⟩ := PT4.Fac.chain_up (rk x B - rk x A) hA hB h (by omega)
  obtain ⟨q, q0, q1, q2⟩ := PT4.Fac.chain_up (D + 2 - rk x B) hB (vf_univ x) (Set.subset_univ _) (by rw [ru P]; omega)
  let f : ℕ → Set V := fun i => if i ≤ rk x A then g i else if i ≤ rk x B then p (i - rk x A) else if i ≤ D + 2 then q (i - rk x B) else Set.univ
  have f1 : ∀ i, i ≤ rk x A → f i = g i := fun i h => if_pos h
  have f2 : ∀ i, rk x A ≤ i → i ≤ rk x B → f i = p (i - rk x A) := fun i h h' => by
    by_cases k : i = rk x A
    · rw [f1 i k.le, k, g1, Nat.sub_self, p0]
    · show (if i ≤ rk x A then g i else if i ≤ rk x B then p (i - rk x A) else _) = _
      rw [if_neg (by omega), if_pos h']
  have f3 : ∀ i, rk x B ≤ i → i ≤ D + 2 → f i = q (i - rk x B) := fun i h h' => by
    by_cases k : i = rk x B
    · rw [f2 i (by omega) k.le, k, Nat.sub_self, q0, p1]
    · show (if i ≤ rk x A then g i else if i ≤ rk x B then p (i - rk x A) else if i ≤ D + 2 then q (i - rk x B) else _) = _
      rw [if_neg (by omega), if_neg (by omega), if_pos h']
  refine ⟨f, PT4.Dw.chn (ru P) (fun i hi => ?_) fun i hi => ?_, by rw [f1 _ le_rfl, g1], by rw [f2 _ rl le_rfl, p1]⟩
  · by_cases a : i < rk x A
    · rw [f1 i a.le, f1 (i + 1) a]; exact ⟨(g2 i a).1, (g2 i a).2.1⟩
    · by_cases b : i < rk x B
      · rw [f2 i (by omega) b.le, f2 (i + 1) (by omega) b, show i + 1 - rk x A = i - rk x A + 1 by omega]; exact p2 _ (by omega)
      · rw [f3 i (by omega) hi.le, f3 (i + 1) (by omega) hi, show i + 1 - rk x B = i - rk x B + 1 by omega]; exact q2 _ (by omega)
  · by_cases k : i = D + 2
    · rw [f3 i (by omega) k.le, k, q1]
    · show (if i ≤ rk x A then g i else if i ≤ rk x B then p (i - rk x A) else if i ≤ D + 2 then q (i - rk x B) else Set.univ) = _
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- each flag has a neighbour at each place -/
theorem nbr (P : Pol x l) {f : ℕ → Set V} (h : Fl x (D + 2) f) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ D + 1) : ∃ f', Adj x (D + 2) k f f' := by
  classical
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have a := h.1 i (by omega)
  have b := h.1 (i + 1) (by omega)
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := diamond a.1 b.1 (h.vf (i + 2)) a.2.1.1 b.2.1
  have r2 := h.rk_eq (ru P) (show i + 2 ≤ D + 2 by omega)
  have r0 := h.rk_eq (ru P) (show i ≤ D + 2 by omega)
  have ne : H ≠ f (i + 1) := by
    rintro rfl
    exact a.2.1.2 fun v hv => h4 v hv hv
  refine ⟨_, h, h.upd (i := i) (by omega) (Z := H) ⟨a.1, h2, h5.symm⟩ ⟨h1, lt_of_le_of_ne h3 fun q => by rw [q] at h5; omega, by omega⟩, fun k hk => Function.update_of_ne hk _ _, by rw [Function.update_self]; exact ne⟩

end one

end PL.M6.Trunc
