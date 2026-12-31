/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.TruncVertices
public import Library.MarkedFacetSteps.Preparation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `Xv`: The vertices of X': the marked vertices, and the u_φ. `nm`: The member k of a flag as a name.

=== STATEMENTS
* r1_eq : a vertex that is on a face of rank 1 is this face
* flq : a flag through an unmarked vertex and a face
* flr : a flag through each face that is not marked
* edg : THE EDGES AT u_φ: for each place there is a vertex on the other forms of the flag and not on this one
* sgn : THE TABLE OF X'
* ray_u : The forms of a flag determine u_φ up to a factor
* fnm : An unmarked facet as a name
* wfac : W_G = l_G for the facets G that are not marked
* sub : X' is in X
* p3face : (P3), the face: each marked vertex lies on a face that is not marked and not a facet
* p3 : (P3)
* pol' : X' IS A POLYTOPE with the vertices `Vx` and the facets `Nm`
-/

/-! # Marked facet steps: trunc polytope

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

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

open PT4.Fac (fcv US)

section inst

variable {V Φ : Type} [Fintype V] [Fintype Φ] (T : Φ → V → Prop) (Mk : Set Φ) (D : ℕ)

noncomputable instance fN : Fintype (Nm T Mk) := @Fintype.ofFinite _ (by unfold Nm; infer_instance)

noncomputable instance fA : Fintype {v : V // v ∈ mA T Mk} := Fintype.ofFinite _

instance nG : Finite (Flg T Mk D) := by
  refine Finite.of_injective (fun φ : Flg T Mk D => fun i : Fin (D + 2) => φ.1 i.1) fun φ φ' h => Subtype.ext (funext fun i => ?_)
  by_cases q : i < D + 2
  · exact congrFun h ⟨i, q⟩
  · rw [φ.2.2.2.1 i (by omega), φ'.2.2.2.1 i (by omega)]

noncomputable instance fG : Fintype (Flg T Mk D) := Fintype.ofFinite _

end inst

section pol

variable {V Φ : Type} [Fintype V] [Fintype Φ] {D : ℕ} {x : V → EV (D + 2)} {l : Φ → EV (D + 2)} {T : Φ → V → Prop} {Mk : Set Φ} {C : ℝ} {e : ℕ → ℝ}

/-- the vertices of X': the marked vertices, and the u_φ -/
noncomputable def Xv (x : V → EV (D + 2)) (l : Φ → EV (D + 2)) (T : Φ → V → Prop) (Mk : Set Φ) (e : ℕ → ℝ) : Vx T Mk D → EV (D + 2)
  | .inl a => x a.1
  | .inr φ => uu T Mk l e φ.1

variable (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ T f v) (B : Bd x l T Mk C) (E : Ep D (16 * (D + 2) * C ^ 4) e)
  (one : ∀ τ, Fa T τ → τ ≠ Set.univ → τ ∩ mA T Mk = ∅ ∨ InA T Mk (τ ∩ mA T Mk)) (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) (hD : 2 ≤ D)

omit [Fintype V] [Fintype Φ] in
theorem flg_mono (φ : Flg T Mk D) {k : ℕ} (h1 : 1 ≤ k) : φ.1 1 ⊆ φ.1 k := by
  induction k, h1 using Nat.le_induction with
  | base => exact subset_rfl
  | succ k h ih =>
    by_cases q : k < D + 2
    · exact Set.Subset.trans ih (φ.2.2.1 k q).2.1
    · rw [φ.2.2.2.1 (k + 1) (by omega)]; exact Set.subset_univ _

/-- the member k of a flag as a name -/
def nm (φ : Flg T Mk D) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ D + 1) : Nm T Mk :=
  .inl ⟨φ.1 k, (φ.2.2.1 k (by omega)).1, by
    have := (φ.2.2.1 (k - 1) (by omega)).2
    rw [show k - 1 + 1 = k by omega] at this
    exact Set.nonempty_iff_ne_empty.2 fun q => by rw [q] at this; exact this.2 (Set.empty_subset _),
    fun q => by have := (φ.2.2.1 k (by omega)).2; rw [q] at this; exact this.2 (Set.subset_univ _), fun ⟨f, hf, h⟩ => φ.2.2.2.2 ⟨f, hf, by
      exact (flg_mono φ h1).trans h⟩⟩

include P tb

theorem flg_rk (φ : Flg T Mk D) {k : ℕ} (h : k ≤ D + 2) : rk x (φ.1 k) = k := (flg_fl P tb φ).rk_eq (ru P) h

theorem tb_nm (φ φ' : Flg T Mk D) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ D + 1) : Tb T Mk D (nm φ k h1 h2) (.inr φ') ↔ φ'.1 k = φ.1 k := by
  constructor
  · rintro ⟨i, i1, i2, h⟩
    have a := flg_rk P tb φ' (show i ≤ D + 2 by omega)
    have h : φ'.1 i = φ.1 k := h
    rw [h, flg_rk P tb φ (by omega)] at a
    subst a; exact h
  · exact fun h => ⟨k, h1, h2, h⟩

/-- a vertex that is on a face of rank 1 is this face -/
theorem r1_eq {τ : Set V} (h : Vf x τ) (r : rk x τ = 1) {v : V} (hv : v ∈ τ) : {v} = τ :=
  eq_of_rk (v1 P tb v).1 (Set.singleton_subset_iff.2 hv) (by rw [r, (v1 P tb v).2])

/-- a flag through an unmarked vertex and a face -/
theorem flq {q : V} (hq : q ∉ mA T Mk) {ρ : Set V} (h : Fa T ρ) (hm : q ∈ ρ) : ∃ φ : Flg T Mk D, φ.1 1 = {q} ∧ φ.1 (rk x ρ) = ρ := by
  obtain ⟨f, h1, h2, h3⟩ := flag2 P (v1 P tb q).1 ((fa_vf P tb _).1 h) (Set.singleton_subset_iff.2 hm)
  rw [(v1 P tb q).2] at h2
  exact ⟨ofFl P tb h1 (by rw [h2]; rintro ⟨f, hf, k⟩; exact hq ⟨f, hf, k rfl⟩), h2, h3⟩

include one in
theorem free {ρ : Set V} (h : Fa T ρ) (ne : ρ.Nonempty) (nu : ρ ≠ Set.univ) (n : ¬ InA T Mk ρ) : ∃ q ∈ ρ, q ∉ mA T Mk := by
  by_contra k
  push Not at k
  have : ρ ∩ mA T Mk = ρ := Set.inter_eq_left.2 k
  rcases one ρ h nu with q | q
  · rw [this] at q; exact ne.ne_empty q
  · rw [this] at q; exact n q

include one in
/-- a flag through each face that is not marked -/
theorem flr (ρ : {τ : Set V // Fa T τ ∧ τ.Nonempty ∧ τ ≠ Set.univ ∧ ¬ InA T Mk τ}) : ∃ (φ : Flg T Mk D) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ D + 1), nm φ k h1 h2 = .inl ρ := by
  obtain ⟨ρ, h, ne, nu, n⟩ := ρ
  obtain ⟨q, q1, q2⟩ := free P tb one h ne nu n
  obtain ⟨φ, -, h2⟩ := flq P tb q2 h q1
  have v := (fa_vf P tb _).1 h
  have r1 := face_rk_lt (v0 P) (lt_of_le_of_ne (Set.empty_subset _) ne.ne_empty.symm)
  have r2 := face_rk_lt v (lt_of_le_of_ne (Set.subset_univ _) nu)
  rw [ru P] at r2
  exact ⟨φ, rk x ρ, by omega, by omega, congrArg Sum.inl (Subtype.ext h2)⟩

/-- THE EDGES AT u_φ: for each place there is a vertex on the other forms of the flag and not on this one -/
theorem edg (φ : Flg T Mk D) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ D + 1) : ∃ i : Vx T Mk D, (∀ j (j1 : 1 ≤ j) (j2 : j ≤ D + 1), j ≠ k → Tb T Mk D (nm φ j j1 j2) i) ∧ ¬ Tb T Mk D (nm φ k h1 h2) i := by
  have F := flg_fl P tb φ
  obtain ⟨f', a1, a2, a3, a4⟩ := nbr P F h1 h2
  by_cases q : InA T Mk (f' 1)
  · have k0 : k = 1 := by
      by_contra t
      exact φ.2.2.2.2 (by rw [← a3 1 (Ne.symm t)]; exact q)
    subst k0
    have c := (a2.1 0 (by omega)).2.1
    rw [a2.zero (v0 P) (ru P)] at c
    obtain ⟨a, ha, -⟩ := Set.exists_of_ssubset c
    obtain ⟨f, hf, k⟩ := q
    refine ⟨.inl ⟨a, f, hf, k ha⟩, fun j j1 j2 hj => ?_, fun t => ?_⟩
    · show a ∈ φ.1 j
      rw [← a3 j hj]; exact fl_mono a2 j1 ha
    · have t : a ∈ φ.1 1 := t
      exact a4 (by rw [← r1_eq P tb (a2.vf 1) (a2.rk_eq (ru P) (by omega)) ha, r1_eq P tb (F.vf 1) (F.rk_eq (ru P) (by omega)) t])
  · refine ⟨.inr (ofFl P tb a2 q), fun j j1 j2 hj => (tb_nm P tb φ _ j1 j2).2 (a3 j hj), fun t => a4 ((tb_nm P tb φ _ h1 h2).1 t)⟩

include B E one

/-- THE TABLE OF X' -/
theorem sgn (ψ : Nm T Mk) (i : Vx T Mk D) : 0 ≤ Wf T Mk l (rk x) e ψ ⬝ᵥ Xv x l T Mk e i ∧ (Wf T Mk l (rk x) e ψ ⬝ᵥ Xv x l T Mk e i = 0 ↔ Tb T Mk D ψ i) := by
  rcases ψ with ⟨ρ, h, ne, nu, n⟩ | ⟨f, hf⟩ <;> rcases i with ⟨a, ha⟩ | φ
  · exact mk_sg P tb B E h ne nu ha
  · by_cases k : ∃ i, 1 ≤ i ∧ i ≤ D + 1 ∧ φ.1 i = ρ
    · have : Wf T Mk l (rk x) e (.inl ⟨ρ, h, ne, nu, n⟩) ⬝ᵥ Xv x l T Mk e (.inr φ) = 0 := by
        obtain ⟨i, i1, i2, rfl⟩ := k
        show (al T l (φ.1 i) - e (rk x (φ.1 i)) • al T l (φ.1 i ∩ mA T Mk)) ⬝ᵥ uu T Mk l e φ.1 = 0
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, flg_rk P tb φ (by omega), (uu_eq P tb B E φ).2 i i1 i2, sub_self]
      exact ⟨this.ge, iff_of_true this k⟩
    · have : 0 < Wf T Mk l (rk x) e (.inl ⟨ρ, h, ne, nu, n⟩) ⬝ᵥ Xv x l T Mk e (.inr φ) := by
        show 0 < (al T l ρ - e (rk x ρ) • al T l (ρ ∩ mA T Mk)) ⬝ᵥ uu T Mk l e φ.1
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        exact (uu_pos P tb B E one φ h ne.ne_empty nu fun i i1 i2 q => k ⟨i, i1, i2, q⟩).2
      exact ⟨this.le, iff_of_false this.ne' k⟩
  · exact ⟨P.nn f a, tb f a⟩
  · have : 0 < l f ⬝ᵥ uu T Mk l e φ.1 := by
      rw [← al_fac P tb f]
      refine (uu_pos P tb B E one φ ((fa_vf P tb _).2 (vfac P tb f)) (fun q => ?_) (fac_ne P tb f) fun i i1 i2 q => ?_).1
      · have := rfac P tb f; rw [q, rk_empty] at this; omega
      · exact φ.2.2.2.2 ⟨f, hf, by rw [← q]; exact fl_mono (flg_fl P tb φ) i1⟩
    exact ⟨this.le, iff_of_false this.ne' not_false⟩

omit one in
theorem wnm (φ : Flg T Mk D) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ D + 1) (z : EV (D + 2)) : Wf T Mk l (rk x) e (nm φ k h1 h2) ⬝ᵥ z = (R1 T Mk l e φ.1 *ᵥ z) ⟨k, by omega⟩ := by
  rw [r1_iff P tb B E k h1 h2]
  show (al T l (φ.1 k) - e (rk x (φ.1 k)) • al T l (φ.1 k ∩ mA T Mk)) ⬝ᵥ z = _
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, flg_rk P tb φ (by omega)]

omit one in
/-- the forms of a flag determine u_φ up to a factor -/
theorem ray_u (φ : Flg T Mk D) {z : EV (D + 2)} (h : ∀ k (h1 : 1 ≤ k) (h2 : k ≤ D + 1), Wf T Mk l (rk x) e (nm φ k h1 h2) ⬝ᵥ z = 0) : z = (al T l (φ.1 0) ⬝ᵥ z) • uu T Mk l e φ.1 := by
  have u := uu_eq P tb B E φ
  rw [← sub_eq_zero]
  refine r1_inj P tb B E φ ?_ fun i i1 i2 => ?_
  · rw [dotProduct_sub, dotProduct_smul, u.1, smul_eq_mul, mul_one, sub_self]
  · have := h i i1 i2
    rw [wnm P tb B E, r1_iff P tb B E i i1 i2, sub_eq_zero] at this
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, this, u.2 i i1 i2]; simp only [smul_eq_mul]; ring

omit one in
theorem sg_u (φ : Flg T Mk D) : al T l ∅ ⬝ᵥ uu T Mk l e φ.1 = 1 := by have := (uu_eq P tb B E φ).1; rwa [φ.2.1] at this

omit B E one in
theorem sg_x (v : V) : 0 < al T l ∅ ⬝ᵥ x v := al_pos P tb ((fa_vf P tb _).2 (v0 P)) (Set.notMem_empty v)

omit one in
theorem sg_v (i : Vx T Mk D) : 0 < al T l ∅ ⬝ᵥ Xv x l T Mk e i := by
  rcases i with a | φ
  · exact sg_x P tb a.1
  · show 0 < al T l ∅ ⬝ᵥ uu T Mk l e φ.1
    rw [sg_u P tb B E]; exact one_pos

omit B E in
/-- an unmarked facet as a name -/
theorem fnm (dis : ∀ f ∈ Mk, ∀ g ∈ Mk, ∀ v, T f v → T g v → f = g) {f : Φ} (hf : f ∉ Mk) : Fa T (Zf T f) ∧ (Zf T f).Nonempty ∧ Zf T f ≠ Set.univ ∧ ¬ InA T Mk (Zf T f) :=
  ⟨(fa_vf P tb _).2 (vfac P tb f), Set.nonempty_iff_ne_empty.2 fun q => by have := rfac P tb f; rw [q, rk_empty] at this; omega, fac_ne P tb f, fun ⟨g, hg, h⟩ => hf (by rw [← fac_le P tb h]; exact hg)⟩

omit B one in
/-- W_G = l_G for the facets G that are not marked -/
theorem wfac {f : Φ} (h) : Wf T Mk l (rk x) e (.inl ⟨Zf T f, h⟩) = l f := by
  show al T l (Zf T f) - e (rk x (Zf T f)) • al T l (Zf T f ∩ mA T Mk) = l f
  rw [rfac P tb f, E.t, zero_smul, sub_zero, al_fac P tb]

include dis

omit B in
/-- X' is in X -/
theorem sub {z : EV (D + 2)} (h : ∀ ψ, 0 ≤ Wf T Mk l (rk x) e ψ ⬝ᵥ z) (f : Φ) : 0 ≤ l f ⬝ᵥ z := by
  by_cases q : f ∈ Mk
  · exact h (.inr ⟨f, q⟩)
  · have := h (.inl ⟨_, fnm P tb one dis q⟩)
    rwa [wfac P tb E] at this

include hD in
omit B E in
/-- (P3), the face: each marked vertex lies on a face that is not marked and not a facet -/
theorem p3face {a : V} (ha : a ∈ mA T Mk) : ∃ τ, Fa T τ ∧ a ∈ τ ∧ τ ≠ Set.univ ∧ ¬ InA T Mk τ ∧ rk x τ ≤ D := by
  obtain ⟨F, hF, aF⟩ := ha
  -- a facet G ≠ F through a
  obtain ⟨G, aG, nG⟩ : ∃ G, T G a ∧ G ≠ F := by
    by_contra q
    push Not at q
    have : Zf T F ⊆ {a} := fun v hv => by
      by_contra t
      obtain ⟨f, f1, f2⟩ := in_fac tb ((fa_vf P tb _).2 (v1 P tb a).1) t
      rw [q f (f1 rfl)] at f2; exact f2 hv
    have := rk_mono (x := x) this
    rw [rfac P tb, (v1 P tb a).2] at this; omega
  have notF : ∀ τ, Vf x τ → a ∈ τ → InA T Mk τ → τ ⊆ Zf T F := fun τ _ h ⟨g, hg, k⟩ => by rw [dis F hF g hg a aF (k h)]; exact k
  obtain ⟨f, h1, h2, h3⟩ := flag2 P (v1 P tb a).1 (vfac P tb G) (Set.singleton_subset_iff.2 aG)
  rw [(v1 P tb a).2] at h2
  rw [rfac P tb] at h3
  have rD := h1.rk_eq (ru P) (show D ≤ D + 2 by omega)
  have mem : ∀ {f' : ℕ → Set V}, Fl x (D + 2) f' → f' 1 = {a} → a ∈ f' D := fun h q => fl_mono h (show 1 ≤ D by omega) (by rw [q]; rfl)
  have ne : ∀ {f' : ℕ → Set V}, Fl x (D + 2) f' → f' D ≠ Set.univ := fun h q => by have := h.rk_eq (ru P) (show D ≤ D + 2 by omega); rw [q, ru P] at this; omega
  by_cases i1 : InA T Mk (f D)
  · obtain ⟨f', a1, a2, a3, a4⟩ := nbr P h1 (k := D) (by omega) (by omega)
    have h2' : f' 1 = {a} := by rw [a3 1 (by omega), h2]
    have h3' : f' (D + 1) = Zf T G := by rw [a3 (D + 1) (by omega), h3]
    have rD' := a2.rk_eq (ru P) (show D ≤ D + 2 by omega)
    refine ⟨f' D, (fa_vf P tb _).2 (a2.vf D), mem a2 h2', ne a2, fun i2 => a4 ?_, rD'.le⟩
    have k1 := notF _ (h1.vf D) (mem h1 h2) i1
    have k2 := notF _ (a2.vf D) (mem a2 h2') i2
    have g1 : f D ⊆ Zf T G := by rw [← h3]; exact fl_mono h1 (Nat.le_succ D)
    have g2 : f' D ⊆ Zf T G := by rw [← h3']; exact fl_mono a2 (Nat.le_succ D)
    have vi := inter_face (vfac P tb F) (vfac P tb G)
    have ri := face_rk_lt vi (lt_of_le_of_ne Set.inter_subset_left fun q => nG (fac_le P tb (Set.inter_eq_left.1 q)))
    rw [rfac P tb] at ri
    rw [eq_of_rk (h1.vf D) (Set.subset_inter k1 g1) (by omega), eq_of_rk (a2.vf D) (Set.subset_inter k2 g2) (by omega)]
  · exact ⟨f D, (fa_vf P tb _).2 (h1.vf D), mem h1 h2, ne h1, i1, rD.le⟩

include hD in
omit B in
/-- (P3) -/
theorem p3 (a : {v // v ∈ mA T Mk}) (z : EV (D + 2)) (h : ∀ ψ : Nm T Mk, Tb T Mk D ψ (.inl a) → (∃ g, Tb T Mk D ψ (.inr g)) → Wf T Mk l (rk x) e ψ ⬝ᵥ z = 0) : ∃ c : ℝ, z = c • x a.1 := by
  classical
  obtain ⟨a, F, hF, aF⟩ := a
  have h' : ∀ ρ (k : Fa T ρ ∧ ρ.Nonempty ∧ ρ ≠ Set.univ ∧ ¬ InA T Mk ρ), a ∈ ρ → Wf T Mk l (rk x) e (.inl ⟨ρ, k⟩) ⬝ᵥ z = 0 := fun ρ k ha => by
    obtain ⟨φ, i, i1, i2, q⟩ := flr P tb one ⟨ρ, k⟩
    exact h _ ha ⟨φ, by rw [← q]; exact (tb_nm P tb φ φ i1 i2).2 rfl⟩
  have g1 : ∀ f, f ∉ Mk → T f a → l f ⬝ᵥ z = 0 := fun f hf fa => by
    have := h' _ (fnm P tb one dis hf) fa
    rwa [wfac P tb E] at this
  have uq : ∀ f ∈ Mk, T f a → f = F := fun f hf fa => dis f hf F hF a fa aF
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := p3face P tb one dis hD ⟨F, hF, aF⟩
  have e0 := E.p _ t5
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
    rw [al_dot, Finset.sum_eq_single F (fun f _ hf => ?_) fun h => (h (Finset.mem_univ _)).elim, if_pos sF]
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
  have S := sgn P tb B E one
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
        rw [dotProduct_mulVec, vecMul_vecMul, PT4.Pa.iv_mul (det1 P tb B E φ), vecMul_one]
      have hu : R1 T Mk l e φ.1 *ᵥ uu T Mk l e φ.1 = Pi.single 0 1 := by unfold uu; rw [mulVec_mulVec, mul_iv (det1 P tb B E φ), one_mulVec]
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
          rw [wnm P tb B E]; exact t
        · by_cases j0' : j'.1 = 0
          · rw [show j' = 0 from Fin.ext j0', c0, zero_mul]
          · have := (S _ _).2.2 (i1 j'.1 (by omega) (by omega) fun t => hj' (Fin.ext t))
            rw [wnm P tb B E] at this
            rw [this, mul_zero]
      refine ⟨c ⟨k, by omega⟩, dotProduct_eq _ _ fun z => ?_⟩
      rw [hc, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (D + 2)) (fun j _ hj => by rw [cj j fun t => hj (Fin.ext t), zero_mul]) (fun h => (h (Finset.mem_univ _)).elim), smul_dotProduct, smul_eq_mul, wnm P tb B E]
    · exact P.kf f.1 g fun v hv => hg (.inl ⟨v, f.1, f.2, (tb _ _).1 hv⟩) hv
  have fu : ∀ (f : {f // f ∈ Mk}) (φ : Flg T Mk D), 0 < l f.1 ⬝ᵥ uu T Mk l e φ.1 := fun f φ => lt_of_le_of_ne (S (.inr f) (.inr φ)).1 fun t => ((S (.inr f) (.inr φ)).2.1 t.symm).elim
  have nz : ∀ ψ, ∃ i, 0 < Wf T Mk l (rk x) e ψ ⬝ᵥ Xv x l T Mk e i := by
    rintro (ρ | f)
    · obtain ⟨φ, k, k1, k2, q⟩ := flr P tb one ρ
      obtain ⟨i, -, i2⟩ := edg P tb φ k1 k2
      rw [q] at i2
      exact ⟨i, lt_of_le_of_ne (S _ _).1 fun t => i2 ((S _ _).2.1 t.symm)⟩
    · exact ⟨.inr φ0, fu f φ0⟩
  refine ⟨fun ψ i => (S ψ i).1, ⟨al T l ∅, sg_v P tb B E⟩, nz, ?_, kf, ?_, ?_, ?_⟩
  · -- kv
    rintro (a | φ) y hy
    · exact p3 P tb E one dis hD a y fun ψ h _ => hy ψ ((S _ _).2.2 h)
    · exact ⟨_, ray_u P tb B E φ fun k k1 k2 => hy _ ((S _ _).2.2 ((tb_nm P tb φ φ k1 k2).2 rfl))⟩
  · -- iv
    have nx : ∀ i, Xv x l T Mk e i ≠ 0 := fun i q => by have := sg_v P tb B E i; rw [q, dotProduct_zero] at this; exact lt_irrefl _ this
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
    have sb : ∀ {z : EV (D + 2)}, (∀ ψ, 0 ≤ Wf T Mk l (rk x) e ψ ⬝ᵥ z) → ∀ f, 0 ≤ l f ⬝ᵥ z := fun h => sub P tb E one dis h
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
          chn1 P tb B E one y0 hX hm hW ρ.2.1 ρ'.2.1 ρ.2.2.2.1 ρ'.2.2.2.1 h h'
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
        have φ1 : ∀ r (h : 1 ≤ r ∧ r ≤ D + 1), φ r = (ρ r h).1 := fun r h => dif_pos h
        have φ0' : φ 0 = ∅ := by show (if h : 1 ≤ 0 ∧ 0 ≤ D + 1 then _ else if (0 : ℕ) = 0 then ∅ else Set.univ) = _; rw [dif_neg (by omega), if_pos rfl]
        have φ2 : ∀ r, D + 2 ≤ r → φ r = Set.univ := fun r h => by show (if h : 1 ≤ r ∧ r ≤ D + 1 then _ else if r = 0 then ∅ else Set.univ) = _; rw [dif_neg (by omega), if_neg (by omega)]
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
        have yu := ray_u P tb B E ψ (z := y) fun k k1 k2 => by
          have : nm ψ k k1 k2 = .inl (ρ k ⟨k1, k2⟩) := congrArg Sum.inl (Subtype.ext (φ1 k ⟨k1, k2⟩))
          rw [this]; exact hρ k ⟨k1, k2⟩
        refine ⟨Pi.single (.inr ψ) (al T l (ψ.1 0) ⬝ᵥ y), fun i => ?_, ?_⟩
        · by_cases q : i = .inr ψ
          · subst q; rw [Pi.single_eq_same]; exact al_nn hX _
          · rw [Pi.single_eq_of_ne q]
        · rw [Finset.sum_eq_single (.inr ψ : Vx T Mk D) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]
          exact yu

end pol

end PL.M6.Trunc
