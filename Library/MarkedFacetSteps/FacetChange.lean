/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.GrowStep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
change. Let σ = 1 be the common scale, and let N_j be a continuous vector with l_j(N_j) = 1. The linear map p_0 ↦ c_j, p_1 ↦ c_j + N_j, x ↦ x takes Q_j to a slab with the ends F_j and K_j + N_j; each other facet form of it is φ(p_1) - φ(p_0) > 0 at N_j. Let p̂ be the sum of the vertices of X_y. For ε(y) > 0 small, the linear map z ↦ z + εσ(z)p̂ moves X_y to a polytope C with the same lattice, and z ↦ z + l_j(z)(εp̂ - N_j) moves the slab j; the ends F_j stay and the other end becomes the facet K_j of C. The facet forms of each slab (but that of the common facet) are positive at the vertices of C outside the common facet and at the vertices of the other slabs, and the facet forms of C (but that of the common facet) are positive at the vertices of the slab outside the common facet: at ε = 0 the vertices of the slab go into the relative interior of K_j by eq:grow. All these conditions are finitely many strict inequalities for ε, solved by one continuous function ε(y) (on a compact set by one constant). So the union of C and the slabs is convex, its facets are those of C and of the slabs except the common ones, and the lattice does not depend on y.

Definitions. `Core`: a family of 4-polytopes (as cones in R^5) with coordinates in the class F and one table; the marked facets are pairwise disjoint, the facet j has the vertices K_j and the form l_j; the form σ is positive on all polytopes. `pt`: a point α p_0 + β p_1 + x of R p_0 + R p_1 + R^3. `SlabGrow`: A SLAB from the body D to the body D' (paper, start of the section on two facets) with the condition eq:grow of st:change: a continuous family of 4-polytopes in R p_0 + R p_1 + R^3 with one table; β = 0 gives the facet p_0 + D and α = 0 gives the facet p_1 + D'; for each other facet form φ it is φ(p_1) > φ(p_0). `Tm`: The map (α, β, x) ↦ α c + β (c + N) + ∑ x_i b_i as a matrix.

=== STATEMENTS
* growStepS : The step for each class F of functions;
* grow_of_slab : a slab in the coordinates p_0, p_1, X gives one step `Grow` in R^5
-/

/-! # Marked facet steps: facet change

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PL.M6.Change

open PT4.Dm PT4.Jc PT4.Jl PT4.Mf PT4.Jp

/-- a family of 4-polytopes (as cones in R^5) with coordinates in the class F and one table; the marked facets are pairwise disjoint, the facet j has the vertices K_j and the form l_j; the form σ is positive on all polytopes -/
def Core {S : Type} (F : Set (S → ℝ)) (σ : S → EV 5) {J : Type} {V : J → Type} (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (f : J → Φ), Fam F x m Z ∧
    (∀ y j v, x y (e j v) = g y j v) ∧ (∀ y j, m y (f j) = l j y) ∧ (∀ j w, Z (f j) w ↔ ∃ v, w = e j v) ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ w, Z (f i) w → ¬ Z (f j) w) ∧ ∀ y w, 0 < σ y ⬝ᵥ x y w

/-- a point α p_0 + β p_1 + x of R p_0 + R p_1 + R^3 -/
def pt (α β : ℝ) (x : EV 3) : EV 5 := vecCons α (vecCons β x)

/-- A SLAB from the body D to the body D' (paper, start of the section on two facets) with the condition eq:grow of st:change: a continuous family of 4-polytopes in R p_0 + R p_1 + R^3 with one table; β = 0 gives the facet p_0 + D and α = 0 gives the facet
p_1 + D'; for each other facet form φ it is φ(p_1) > φ(p_0) -/
def SlabGrow {S : Type} [TopologicalSpace S] {V V' : Type} (D : S → V → EV 3) (D' : S → V' → EV 3) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : V → W) (e' : V' → W) (f0 f1 : Φ), Fam {f : S → ℝ | Continuous f} x m Z ∧
    (∀ y v, x y (e v) = pt 1 0 (D y v)) ∧ (∀ y v, x y (e' v) = pt 0 1 (D' y v)) ∧ (∀ y, m y f0 = pt 0 1 0) ∧ (∀ y, m y f1 = pt 1 0 0) ∧
    (∀ w, Z f0 w ↔ ∃ v, w = e v) ∧ (∀ w, Z f1 w ↔ ∃ v, w = e' v) ∧ Function.Injective e ∧ Function.Injective e' ∧ ∀ y f, f ≠ f0 → f ≠ f1 → m y f ⬝ᵥ pt 1 0 0 < m y f ⬝ᵥ pt 0 1 0

/-- the step for each class F of functions; -/
theorem growStepS {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {J : Type} [Fintype J] {V U : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (U j)] {σ : S → EV 5} (σr : CV F σ) {l : J → S → EV 5} {g : S → ∀ j, V j → EV 5} {K : S → ∀ j, U j → EV 5}
    (X : Core F σ l K) (D : ∀ j, Grow F (l j) σ (fun y => g y j) fun y => K y j) : ExtM F l g := by
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, q5, σ0⟩ := X
  classical
  choose sg Wj Φj iW iΦ xj mj Zj eb et f0 f1 N FM Nr lN xb xt mb z0 z1 dj i0 i1 ph using D
  let p : S → EV 5 := fun y => ∑ w, x y w
  have lr : ∀ j, CV F (l j) := fun j => by have := P.lr (f j); simpa only [q2] using this
  have pr : CV F p := CV.sum hF P.xr
  have lp : ∀ y j, 0 < l j y ⬝ᵥ p y := fun y j => by
    rw [dotProduct_sum, ← q2]
    obtain ⟨w, hw⟩ := (P.pol y).nz (f j)
    exact Finset.sum_pos' (fun w _ => (P.pol y).nn _ _) ⟨w, Finset.mem_univ w, hw⟩
  have σp : ∀ y, 0 ≤ σ y ⬝ᵥ p y := fun y => by
    show 0 ≤ σ y ⬝ᵥ ∑ w, x y w
    rw [dotProduct_sum]; exact Finset.sum_nonneg fun w _ => (σ0 y w).le
  by_cases neS : IsEmpty S
  · have all : ∀ h : S → ℝ, h ∈ F := fun h => by have e : h = fun _ => 0 := funext fun y => (neS.false y).elim; rw [e]; exact cls_zero hF
    exact ⟨Σ j, V j, J, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 0, fun j w => w.1 = j, fun j v => ⟨j, v⟩, id, ⟨fun y => (neS.false y).elim, fun y => (neS.false y).elim, fun _ _ => all _, fun _ _ => all _⟩,
      fun y => (neS.false y).elim, fun y => (neS.false y).elim, fun j w => ⟨fun h => by obtain ⟨i, v⟩ := w; obtain rfl : i = j := h; exact ⟨v, rfl⟩, fun ⟨v, h⟩ => by rw [h]; rfl⟩,
      fun j a b h => eq_of_heq (Sigma.mk.inj h).2, fun i j n w h h' => n (h.symm.trans h')⟩
  rw [not_isEmpty_iff] at neS
  obtain ⟨y0⟩ := neS
  have fi : Function.Injective f := fun a b h => by
    by_contra n
    obtain ⟨v, hv⟩ := fac_vtx (by norm_num) (P.pol y0) (f a)
    have := (P.tab _ _ _).1 hv
    exact q5 a b n _ this (h ▸ this)
  have f01 : ∀ j, f0 j ≠ f1 j := fun j h => by
    obtain ⟨v, hv⟩ := fac_vtx (by norm_num) ((FM j).pol y0) (f0 j)
    have := ((FM j).tab _ _ _).1 hv
    exact dj j _ this (h ▸ this)
  have ph' : ∀ j y k, k ≠ f1 j → 0 < mj j y k ⬝ᵥ N j y := fun j y k hk => by
    by_cases h : k = f0 j
    · rw [h, mb, lN]; exact one_pos
    · exact ph j y k h hk
  have lK : ∀ y j v, l j y ⬝ᵥ K y j v = 0 := fun y j v => by rw [← q1, ← q2]; exact (P.tab _ _ _).2 ((q3 _ _).2 ⟨v, rfl⟩)
  have lg : ∀ y j v, l j y ⬝ᵥ g y j v = 0 := fun y j v => by rw [show g y j v = xj j y (eb j v) from (xb j y v).symm, ← mb]; exact ((FM j).tab _ _ _).2 ((z0 _ _).2 ⟨v, rfl⟩)
  have R : ∀ y j, (∃ c : ℝ, 0 < c ∧ mj j y (f1 j) = c • (σ y - (1 + σ y ⬝ᵥ N j y) • l j y)) ∧ ∀ w, ¬ Zj j (f1 j) w → ∀ k, k ≠ f j → 0 < m y k ⬝ᵥ (xj j y w - (l j y ⬝ᵥ xj j y w) • N j y) := fun y j => by
    obtain ⟨w0, h0⟩ := fac_vtx (by norm_num) ((FM j).pol y) (f0 j)
    obtain ⟨v, rfl⟩ := (z0 j _).1 (((FM j).tab _ _ _).1 h0)
    have := room (P.pol y) ((FM j).pol y) (f := f j) (f0 := f0 j) (f1 := f1 j) (K := K y j) (e := e j) (e' := et j) (sg := σ y) (N := N j y) (q1 y j) (fun w => (P.tab y _ _).trans (q3 j w)) (xt j y) (fun w => ((FM j).tab y _ _).trans (z1 j w))
      (by rw [mb, q2]) (by rw [q2]; exact lN j y) (ph' j y) (w0 := eb j v) (by rw [q2, ← mb]; exact h0) (by rw [xb]; exact sg j y v)
    rw [q2] at this
    exact ⟨this.1, fun w hw => this.2 w fun h => hw (((FM j).tab _ _ _).1 h)⟩
  -- points z + e s p and the conditions on the small number e
  let zz : S → W ⊕ (Σ j, Wj j) → EV 5 := fun y => Sum.elim (x y) fun w => xj w.1 y w.2 - (l w.1 y ⬝ᵥ xj w.1 y w.2) • N w.1 y
  let ss : S → W ⊕ (Σ j, Wj j) → ℝ := fun y => Sum.elim (fun w => σ y ⬝ᵥ x y w) fun w => l w.1 y ⬝ᵥ xj w.1 y w.2
  let Gd : Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → Prop := Sum.elim (fun k => Sum.elim (fun _ => False) fun w => k ≠ f w.1 ∧ ¬ Zj w.1 (f1 w.1) w.2)
    fun k => Sum.elim (fun w => k.2 ≠ f1 k.1 ∧ ¬ Z (f k.1) w) fun w => w.1 ≠ k.1 ∧ k.2 ≠ f1 k.1 ∧ ¬ Zj w.1 (f1 w.1) w.2
  let av : S → Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → ℝ := fun y k w => Sum.elim (fun k => m y k ⬝ᵥ zz y w) (fun k => (mj k.1 y k.2 ⬝ᵥ N k.1 y) * (l k.1 y ⬝ᵥ zz y w)) k
  let bv : S → Φ ⊕ (Σ j, Φj j) → W ⊕ (Σ j, Wj j) → ℝ := fun y k w => Sum.elim (fun k => (σ y ⬝ᵥ p y) * (m y k ⬝ᵥ zz y w) + ss y w * (m y k ⬝ᵥ p y) + (-(m y k ⬝ᵥ p y)) * (σ y ⬝ᵥ zz y w))
    (fun k => (l k.1 y ⬝ᵥ p y) * (mj k.1 y k.2 ⬝ᵥ zz y w) + (mj k.1 y k.2 ⬝ᵥ N k.1 y) * (ss y w * (l k.1 y ⬝ᵥ p y)) + (-(mj k.1 y k.2 ⬝ᵥ p y)) * (l k.1 y ⬝ᵥ zz y w)) k
  have zr : ∀ w, CV F fun y => zz y w := by
    rintro (w | w)
    · exact P.xr w
    · exact ((FM w.1).xr w.2).sub hF (PT4.Jl.CV.smul hF ((lr w.1).dot hF ((FM w.1).xr w.2)) (Nr w.1))
  have sr : ∀ w, (fun y => ss y w) ∈ F := by
    rintro (w | w)
    · exact σr.dot hF (P.xr w)
    · exact (lr w.1).dot hF ((FM w.1).xr w.2)
  have ar : ∀ k w, (fun y => av y k w) ∈ F := by
    rintro (k | k) w
    · exact (P.lr k).dot hF (zr w)
    · exact hF.mul _ (((FM k.1).lr k.2).dot hF (Nr k.1)) _ ((lr k.1).dot hF (zr w))
  have br : ∀ k w, (fun y => bv y k w) ∈ F := by
    rintro (k | k) w
    · exact hF.add _ (hF.add _ (hF.mul _ (σr.dot hF pr) _ ((P.lr k).dot hF (zr w))) _ (hF.mul _ (sr w) _ ((P.lr k).dot hF pr))) _ (hF.mul _ (cls_neg hF ((P.lr k).dot hF pr)) _ (σr.dot hF (zr w)))
    · exact hF.add _ (hF.add _ (hF.mul _ ((lr k.1).dot hF pr) _ (((FM k.1).lr k.2).dot hF (zr w))) _ (hF.mul _ (((FM k.1).lr k.2).dot hF (Nr k.1)) _ (hF.mul _ (sr w) _ ((lr k.1).dot hF pr)))) _
        (hF.mul _ (cls_neg hF (((FM k.1).lr k.2).dot hF pr)) _ ((lr k.1).dot hF (zr w)))
  have a0 : ∀ y k w, Gd k w → 0 < av y k w := by
    rintro y (k | k) (w | w) h
    · exact h.elim
    · exact (R y w.1).2 w.2 h.2 k h.1
    · refine mul_pos (ph' _ y _ h.1) ?_
      show 0 < l k.1 y ⬝ᵥ x y w
      rw [← q2]; exact pol_pos (P.pol y) fun q => h.2 ((P.tab _ _ _).1 q)
    · refine mul_pos (ph' _ y _ h.2.1) ?_
      show 0 < l k.1 y ⬝ᵥ _
      rw [← q2]; exact (R y w.1).2 w.2 h.2.2 _ fun q => h.1 (fi q).symm
  obtain ⟨M, MF, M0, hM⟩ := big hF (ι := {r : (Φ ⊕ (Σ j, Φj j)) × (W ⊕ (Σ j, Wj j)) // Gd r.1 r.2}) (a := fun y r => bv y r.1.1 r.1.2) (b := fun y r => av y r.1.1 r.1.2) (fun r => br _ _) (fun r => ar _ _) fun y r => a0 y _ _ r.2
  let ε : S → ℝ := fun y => (M y)⁻¹
  have ε0 : ∀ y, 0 < ε y := fun y => inv_pos.2 (M0 y)
  have εr : ε ∈ F := hF.inv _ MF fun y => (M0 y).ne'
  have cond : ∀ y k w, Gd k w → 0 < av y k w + ε y * bv y k w := fun y k w h => by
    have h1 := mul_pos (ε0 y) (hM y ⟨(k, w), h⟩)
    have h2 : ε y * M y = 1 := inv_mul_cancel₀ (M0 y).ne'
    have h3 : ε y * (bv y k w + M y * av y k w) = av y k w + ε y * bv y k w := by linear_combination (av y k w) * h2
    rw [← h3]; exact h1
  -- the moved polytope and the moved slabs
  let X' : S → W → EV 5 := fun y w => sh (σ y) (ε y • p y) (x y w)
  let M' : S → Φ → EV 5 := fun y k => sf (σ y) (ε y • p y) (m y k)
  let u : S → ∀ j, Wj j → EV 5 := fun y j w => sh (l j y) (ε y • p y - N j y) (xj j y w)
  let n : S → ∀ j, Φj j → EV 5 := fun y j k => sf (l j y) (ε y • p y - N j y) (mj j y k)
  have k1 : ∀ y, 0 < 1 + σ y ⬝ᵥ (ε y • p y) := fun y => by
    rw [dotProduct_smul, smul_eq_mul]; have := mul_nonneg (ε0 y).le (σp y); linarith
  have k2e : ∀ y j, 1 + l j y ⬝ᵥ (ε y • p y - N j y) = ε y * (l j y ⬝ᵥ p y) := fun y j => by rw [dotProduct_sub, dotProduct_smul, lN, smul_eq_mul]; ring
  have k2 : ∀ y j, 0 < 1 + l j y ⬝ᵥ (ε y • p y - N j y) := fun y j => by rw [k2e]; exact mul_pos (ε0 y) (lp y j)
  have PX : ∀ y, Pol (X' y) (M' y) := fun y => pol_sh (P.pol y) (k1 y)
  have PY : ∀ y j, Pol (u y j) (n y j) := fun y j => pol_sh ((FM j).pol y) (k2 y j)
  have eX : ∀ y w, xA (X' y) (u y) w = zz y w + (ε y * ss y w) • p y := by
    rintro y (w | w)
    · show sh _ _ _ = _
      simp only [sh, smul_smul, zz, ss, Sum.elim_inl]; rw [mul_comm]
    · show sh _ _ _ = _
      simp only [sh, smul_sub, smul_smul, zz, ss, Sum.elim_inr]; rw [mul_comm]; abel
  have key : ∀ y k w, lA (M' y) (n y) k ⬝ᵥ xA (X' y) (u y) w = av y k w + ε y * bv y k w := by
    rintro y (k | k) w
    · rw [eX]
      show sf _ _ _ ⬝ᵥ _ = _
      simp only [sf, av, bv, Sum.elim_inl, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    · rw [eX]
      show sf _ _ _ ⬝ᵥ _ = _
      simp only [sf, k2e]
      simp only [av, bv, Sum.elim_inr, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have pos : ∀ y k w, Gd k w → 0 < lA (M' y) (n y) k ⬝ᵥ xA (X' y) (u y) w := fun y k w h => by rw [key]; exact cond y k w h
  have tX : ∀ y k w, M' y k ⬝ᵥ X' y w = 0 ↔ Z k w := fun y k w => by
    show sf _ _ _ ⬝ᵥ sh _ _ _ = 0 ↔ _
    rw [sh_dot, mul_eq_zero, or_iff_right (k1 y).ne']; exact P.tab y k w
  have tY : ∀ y j k w, n y j k ⬝ᵥ u y j w = 0 ↔ Zj j k w := fun y j k w => by
    show sf _ _ _ ⬝ᵥ sh _ _ _ = 0 ↔ _
    rw [sh_dot, mul_eq_zero, or_iff_right (k2 y j).ne']; exact (FM j).tab y k w
  have mt : ∀ y j v, X' y (e j v) = u y j (et j v) := fun y j v => by
    show sh _ _ _ = sh _ _ _
    rw [q1, xt]
    show sh _ _ _ = sh _ _ (K y j v + (σ y ⬝ᵥ K y j v) • N j y)
    simp only [sh]
    rw [dotProduct_add, dotProduct_smul, lK, lN, zero_add, smul_eq_mul, mul_one, smul_sub]; abel
  have hf : ∀ y j, ∃ r : ℝ, 0 < r ∧ n y j (f1 j) = -(r • M' y (f j)) := fun y j => by
    obtain ⟨c, c0, hc⟩ := (R y j).1
    refine ⟨c, c0, ?_⟩
    show sf _ _ _ = -(c • sf _ _ _)
    rw [hc, q2]
    funext i
    simp only [sf, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_smul, lN]; ring
  -- the names
  let W2 := W ⊕ {w : Σ j, Wj j // ¬ Zj w.1 (f1 w.1) w.2}
  let Φ2 := {k : Φ // ∀ j, k ≠ f j} ⊕ {k : Σ j, Φj j // k.2 ≠ f1 k.1}
  let ix : W2 → W ⊕ (Σ j, Wj j) := Sum.elim Sum.inl fun w => Sum.inr w.1
  let iy : Φ2 → Φ ⊕ (Σ j, Φj j) := Sum.elim (fun k => Sum.inl k.1) fun k => Sum.inr k.1
  let Z2 : Φ2 → W2 → Prop := Sum.elim (fun k => Sum.elim (fun w => Z k.1 w) fun _ => False) fun k => Sum.elim (fun w => ∃ v, w = e k.1.1 v ∧ Zj k.1.1 k.1.2 (et k.1.1 v)) fun w => ∃ w0, w.1 = ⟨k.1.1, w0⟩ ∧ Zj k.1.1 k.1.2 w0
  have PG : ∀ y, Pol (fun w : W2 => xA (X' y) (u y) (ix w)) fun k : Φ2 => lA (M' y) (n y) (iy k) := fun y => by
    let _ : Fintype {w // pV (W := W) (u y) (n y) f1 Finset.univ w} := Fintype.ofFinite _
    let _ : Fintype {k // pF (Φ := Φ) f f1 Finset.univ k} := Fintype.ofFinite _
    have G := multi_glue (f := f) (t := f1) (by norm_num) (PX y) (PY y) fi (hf y) (fun j w hw => ?_) (fun j w' hw => ?_) (fun j k hk w hw => ?_) (fun j k hk w hw => ?_) (fun i j hij k hk w hw => ?_) Finset.univ inferInstance inferInstance
    · refine pol_via G (fun w => match w with | ⟨.inl w, _⟩ => .inl w | ⟨.inr w, h⟩ => .inr ⟨w, fun q => h.2 ((tY y _ _ _).2 q)⟩) ⟨?_, ?_⟩ (fun k => match k with | ⟨.inl k, h⟩ => .inl ⟨k, fun j => h j (Finset.mem_univ j)⟩ | ⟨.inr k, h⟩ => .inr ⟨k, h.2⟩) ⟨?_, ?_⟩ ?_ ?_
      · rintro ⟨w | w, h⟩ ⟨w' | w', h'⟩ q
        · obtain rfl := Sum.inl.inj q; rfl
        · cases q
        · cases q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inr.inj q); rfl
      · rintro (w | w)
        exacts [⟨⟨.inl w, trivial⟩, rfl⟩, ⟨⟨.inr w.1, Finset.mem_univ _, fun q => w.2 ((tY y _ _ _).1 q)⟩, rfl⟩]
      · rintro ⟨w | w, h⟩ ⟨w' | w', h'⟩ q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inl.inj q); rfl
        · cases q
        · cases q
        · obtain rfl : w = w' := congrArg Subtype.val (Sum.inr.inj q); rfl
      · rintro (w | w)
        exacts [⟨⟨.inl w.1, fun j _ => w.2 j⟩, rfl⟩, ⟨⟨.inr w.1, Finset.mem_univ _, w.2⟩, rfl⟩]
      · rintro ⟨w | w, h⟩ <;> rfl
      · rintro ⟨w | w, h⟩ <;> rfl
    · obtain ⟨v, rfl⟩ := (q3 j w).1 ((tX y _ _).1 hw)
      exact ⟨et j v, (tY y _ _ _).2 ((z1 _ _).2 ⟨v, rfl⟩), mt y j v⟩
    · obtain ⟨v, rfl⟩ := (z1 j w').1 ((tY y _ _ _).1 hw)
      exact ⟨e j v, (tX y _ _).2 ((q3 _ _).2 ⟨v, rfl⟩), (mt y j v).symm⟩
    · exact pos y (.inl k) (.inr ⟨j, w⟩) ⟨hk, fun q => hw ((tY y _ _ _).2 q)⟩
    · exact pos y (.inr ⟨j, k⟩) (.inl w) ⟨hk, fun q => hw ((tX y _ _).2 q)⟩
    · exact pos y (.inr ⟨j, k⟩) (.inr ⟨i, w⟩) ⟨hij, hk, fun q => hw ((tY y _ _ _).2 q)⟩
  have e2 : ∀ j v, ¬ Zj j (f1 j) (eb j v) := fun j v => dj j _ ((z0 j _).2 ⟨v, rfl⟩)
  have c3 : ∀ j (w : W2), Z2 (.inr ⟨⟨j, f0 j⟩, f01 j⟩) w ↔ ∃ v, w = .inr ⟨⟨j, eb j v⟩, e2 j v⟩ := by
    rintro j (w | w)
    · refine iff_of_false ?_ (by simp)
      rintro ⟨v, -, h⟩
      exact dj j _ h ((z1 j _).2 ⟨v, rfl⟩)
    · constructor
      · rintro ⟨w0, h, h'⟩
        obtain ⟨v, rfl⟩ := (z0 j w0).1 h'
        exact ⟨v, congrArg Sum.inr (Subtype.ext h)⟩
      · rintro ⟨v, h⟩
        exact ⟨eb j v, congrArg Subtype.val (Sum.inr.inj h), (z0 j _).2 ⟨v, rfl⟩⟩
  refine ⟨W2, Φ2, inferInstance, inferInstance, fun y w => xA (X' y) (u y) (ix w), fun y k => lA (M' y) (n y) (iy k), Z2, fun j v => .inr ⟨⟨j, eb j v⟩, e2 j v⟩, fun j => .inr ⟨⟨j, f0 j⟩, f01 j⟩, ⟨PG, ?_, ?_, ?_⟩, ?_, ?_, c3, ?_, ?_⟩
  · rintro y (k | k) (w | w)
    · exact tX y _ _
    · exact iff_of_false (pos y (.inl k.1) (.inr w.1) ⟨k.2 _, w.2⟩).ne' not_false
    · by_cases h : Z (f k.1.1) w
      · obtain ⟨v, rfl⟩ := (q3 _ w).1 h
        show n y k.1.1 k.1.2 ⬝ᵥ X' y _ = 0 ↔ ∃ v', _ ∧ _
        rw [mt, tY]
        exact ⟨fun q => ⟨v, rfl, q⟩, fun ⟨v', a, b⟩ => by rw [q4 _ a]; exact b⟩
      · exact iff_of_false (pos y (.inr k.1) (.inl w) ⟨k.2, h⟩).ne' fun ⟨v, a, _⟩ => h ((q3 _ _).2 ⟨v, a⟩)
    · by_cases h : w.1.1 = k.1.1
      · obtain ⟨⟨i, w⟩, h1⟩ := w
        obtain ⟨⟨j, k⟩, h2⟩ := k
        obtain rfl : i = j := h
        show n y i k ⬝ᵥ u y i w = 0 ↔ ∃ w0, (⟨i, w⟩ : Σ j, Wj j) = ⟨i, w0⟩ ∧ _
        rw [tY]
        exact ⟨fun q => ⟨w, rfl, q⟩, fun ⟨w0, a, b⟩ => by rw [eq_of_heq (Sigma.mk.inj a).2]; exact b⟩
      · exact iff_of_false (pos y (.inr k.1) (.inr w.1) ⟨h, k.2, w.2⟩).ne' fun ⟨w0, a, _⟩ => h (congrArg Sigma.fst a)
  · have pe : CV F fun y => ε y • p y := PT4.Jl.CV.smul hF εr pr
    rintro (w | w)
    · exact CV.shr hF σr pe (P.xr w)
    · exact CV.shr hF (lr _) (pe.sub hF (Nr _)) ((FM _).xr _)
  · have pe : CV F fun y => ε y • p y := PT4.Jl.CV.smul hF εr pr
    rintro (k | k)
    · exact CV.sfr hF σr pe (P.lr _)
    · exact CV.sfr hF (lr _) (pe.sub hF (Nr _)) ((FM _).lr _)
  · intro y j v
    show sh _ _ _ = _
    rw [xb]; simp only [sh, lg, zero_smul, add_zero]
  · intro y j
    show sf _ _ _ = _
    rw [mb]; simp only [sf]; rw [← sub_smul]; simp
  · intro j a b h
    have := congrArg Subtype.val (Sum.inr.inj h)
    exact i0 j (eq_of_heq (Sigma.mk.inj this).2)
  · intro i j ij w h h'
    obtain ⟨v, rfl⟩ := (c3 i w).1 h
    obtain ⟨v', h2⟩ := (c3 j _).1 h'
    exact ij (congrArg Sigma.fst (congrArg Subtype.val (Sum.inr.inj h2)))

/-- the map (α, β, x) ↦ α c + β (c + N) + ∑ x_i b_i as a matrix -/
def Tm (c N : EV 5) (b : Fin 3 → EV 5) : Matrix (Fin 5) (Fin 5) ℝ := fun i => vecCons (c i) (vecCons (c i + N i) fun k => b k i)

theorem Tm_pt (c N : EV 5) (b : Fin 3 → EV 5) (α β : ℝ) (x : EV 3) : Tm c N b *ᵥ pt α β x = α • c + β • (c + N) + ∑ k, x k • b k := by
  funext i
  have h : (∑ k, x k • b k) i = (fun k => b k i) ⬝ᵥ x := by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, mul_comm]
  show vecCons (c i) (vecCons (c i + N i) fun k => b k i) ⬝ᵥ vecCons α (vecCons β x) = (α • c + β • (c + N)) i + (∑ k, x k • b k) i
  rw [h, cons_dotProduct_cons, cons_dotProduct_cons]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem pt_eta (q : EV 5) : ∃ α β x, q = pt α β x := ⟨vecHead q, vecHead (vecTail q), vecTail (vecTail q), by simp [pt]⟩

theorem pt_dot (α β α' β' : ℝ) (x x' : EV 3) : pt α β x ⬝ᵥ pt α' β' x' = α * α' + β * β' + x ⬝ᵥ x' := by simp only [pt, cons_dotProduct_cons]; ring

/-- a slab in the coordinates p_0, p_1, X gives one step `Grow` in R^5 -/
theorem grow_of_slab {S : Type} [TopologicalSpace S] [Nonempty S] {V V' : Type} {σ lam c : S → EV 5} {b : S → Fin 3 → EV 5} (lr : CV {f : S → ℝ | Continuous f} lam) (cr : CV {f : S → ℝ | Continuous f} c) (br : ∀ k, CV {f : S → ℝ | Continuous f} fun y => b y k)
    (l0 : ∀ y, lam y ≠ 0) (cl : ∀ y, lam y ⬝ᵥ c y = 0) (cs : ∀ y, σ y ⬝ᵥ c y = 1) (bl : ∀ y k, lam y ⬝ᵥ b y k = 0) (bs : ∀ y k, σ y ⬝ᵥ b y k = 0) (bi : ∀ y, LinearIndependent ℝ (b y)) {D : S → V → EV 3} {D' : S → V' → EV 3} (Q : SlabGrow D D') :
    Grow {f : S → ℝ | Continuous f} lam σ (fun y v => c y + ∑ k, D y v k • b y k) fun y v => c y + ∑ k, D' y v k • b y k := by
  obtain ⟨W, Φ, _, _, x, m, Z, e, e', f0, f1, P, x0, x1, m0, m1, z0, z1, i0, i1, gr⟩ := Q
  have dd : ∀ (u : EV 5) (y : S) (x : EV 3), u ⬝ᵥ (∑ k, x k • b y k) = ∑ k, x k * (u ⬝ᵥ b y k) := fun u y x => by rw [dotProduct_sum]; exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul]
  have σ1 : ∀ y (x : EV 3), σ y ⬝ᵥ (c y + ∑ k, x k • b y k) = 1 := fun y x => by rw [dotProduct_add, dd, cs]; simp [bs]
  have ll : ∀ y, 0 < lam y ⬝ᵥ lam y := fun y => lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun q => l0 y (dotProduct_self_eq_zero.1 q.symm)
  let N : S → EV 5 := fun y => (lam y ⬝ᵥ lam y)⁻¹ • lam y
  have lc : Continuous lam := continuous_pi lr
  have cc : Continuous c := continuous_pi cr
  have bc : Continuous b := continuous_pi fun k => continuous_pi (br k)
  have Nc : Continuous N := ((lc.dotProduct lc).inv₀ fun y => (ll y).ne').smul lc
  have lN : ∀ y, lam y ⬝ᵥ N y = 1 := fun y => by simp only [N, dotProduct_smul, smul_eq_mul]; exact inv_mul_cancel₀ (ll y).ne'
  let T : S → Matrix (Fin 5) (Fin 5) ℝ := fun y => Tm (c y) (N y) (b y)
  have Tl : ∀ y α β x, lam y ⬝ᵥ (T y *ᵥ pt α β x) = β := fun y α β x => by simp only [T, Tm_pt, dotProduct_add, dotProduct_smul, dd, cl, lN, bl]; simp
  have Ts : ∀ y α x, σ y ⬝ᵥ (T y *ᵥ pt α 0 x) = α := fun y α x => by simp only [T, Tm_pt, dotProduct_add, dotProduct_smul, dd, cs, bs]; simp
  have Tk : ∀ y q, T y *ᵥ q = 0 → q = 0 := fun y q h => by
    obtain ⟨α, β, x, rfl⟩ := pt_eta q
    have h1 := Tl y α β x; rw [h, dotProduct_zero] at h1
    rw [← h1] at h ⊢
    have h2 := Ts y α x; rw [h, dotProduct_zero] at h2
    rw [← h2] at h ⊢
    simp only [T, Tm_pt, zero_smul, zero_add] at h
    have := Fintype.linearIndependent_iff.1 (bi y) x h
    rw [show x = 0 from funext this]; simp [pt]
  have Td : ∀ y, (T y).det ≠ 0 := fun y h => by
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
    exact v0 (Tk y v hv)
  have Tu : ∀ y, IsUnit (T y).det := fun y => isUnit_iff_ne_zero.2 (Td y)
  have Tc : Continuous T := by
    refine continuous_matrix fun i j => ?_
    have h1 : Continuous fun y => c y i := cr i
    have h2 : Continuous fun y => N y i := continuous_pi_iff.1 Nc i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
    · exact h1
    · exact h1.add h2
    · exact br k i
  have Ic : Continuous fun y => (T y)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (Tc.matrix_det.inv₀ Td).smul Tc.matrix_adjugate
  have key : ∀ y p q, (p ᵥ* (T y)⁻¹) ⬝ᵥ (T y *ᵥ q) = p ⬝ᵥ q := fun y p q => by rw [← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ (Tu y), one_mulVec]
  have ext : ∀ y (p p' : EV 5), (∀ q, p ⬝ᵥ (T y *ᵥ q) = p' ⬝ᵥ (T y *ᵥ q)) → p = p' := fun y p p' h => by
    refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
    have := h ((T y)⁻¹ *ᵥ (p - p'))
    rw [mulVec_mulVec, mul_nonsing_inv _ (Tu y), one_mulVec] at this
    rw [sub_dotProduct, this, sub_self]
  refine ⟨fun y v => by rw [σ1]; exact one_pos, W, Φ, inferInstance, inferInstance, fun y w => T y *ᵥ x y w, fun y f => m y f ᵥ* (T y)⁻¹, Z, e, e', f0, f1, N, ⟨fun y => ?_, fun y f w => by rw [key]; exact P.tab y f w, fun w => ?_, fun f => ?_⟩,
    fun a => continuous_pi_iff.1 Nc a, lN, fun y v => ?_, fun y v => ?_, fun y => ?_, z0, z1, fun w h h' => ?_, i0, i1, fun y f n n' => ?_⟩
  · exact pol_lin (P.pol y) (LinearEquiv.ofBijective (T y).mulVecLin ⟨(injective_iff_map_eq_zero _).2 fun q h => Tk y q h, fun z => ⟨(T y)⁻¹ *ᵥ z, by show T y *ᵥ _ = _; rw [mulVec_mulVec, mul_nonsing_inv _ (Tu y), one_mulVec]⟩⟩) (fun p => p ᵥ* (T y)⁻¹) (key y)
  · exact fun a => continuous_pi_iff.1 (Tc.matrix_mulVec (continuous_pi (P.xr w))) a
  · exact fun a => continuous_pi_iff.1 (Continuous.matrix_vecMul (continuous_pi (P.lr f)) Ic) a
  · show T y *ᵥ _ = _; rw [x0]; simp [T, Tm_pt]
  · show T y *ᵥ _ = _; rw [x1, σ1]; simp only [T, Tm_pt, zero_smul, zero_add, one_smul]; abel
  · refine ext y _ _ fun q => ?_
    obtain ⟨α, β, z, rfl⟩ := pt_eta q
    show (m y f0 ᵥ* _) ⬝ᵥ _ = _
    rw [key, Tl, m0, pt_dot]; simp
  · obtain ⟨v, rfl⟩ := (z1 w).1 h'
    obtain ⟨y0⟩ := ‹Nonempty S›
    have := (P.tab y0 _ _).2 h
    rw [m0, x1, pt_dot] at this; simp at this
  · have := gr y f n n'
    have e1 : N y = T y *ᵥ pt (-1) 1 0 := by simp only [T, Tm_pt]; simp
    show 0 < (m y f ᵥ* _) ⬝ᵥ _
    rw [e1, key]
    have e2 : pt (-1) 1 0 = pt 0 1 0 - pt 1 0 0 := by funext i; fin_cases i <;> simp [pt]
    rw [e2, dotProduct_sub]; linarith

/--
SOURCE. Let X_y be a continuous family of 4-polytopes with one lattice and with disjoint marked facets K_1, ..., K_m. For each j let F_j(y) be a body in the relative interior of K_j, let c_j be an inner point of F_j, and let Q_j be a slab from F_j - c_j to K_j - c_j
such that φ(p_1) > φ(p_0) for each facet form φ of Q_j other than those of the two ends (eq:grow). Then there is a continuous family of 4-polytopes with one lattice that has F_1, ..., F_m as disjoint facets.
HAND PROOF. Let σ = 1 be the common scale, and let N_j be a continuous vector with l_j(N_j) = 1. The linear map p_0 ↦ c_j, p_1 ↦ c_j + N_j, x ↦ x takes Q_j to a slab with the ends F_j and K_j + N_j; each other facet form of it is φ(p_1) - φ(p_0) > 0 at N_j. Let p̂ be the sum of the vertices of X_y.
For ε(y) > 0 small, the linear map z ↦ z + εσ(z)p̂ moves X_y to a polytope C with the same lattice, and z ↦ z + l_j(z)(εp̂ - N_j) moves the slab j; the ends F_j stay and the other end becomes the facet K_j of C. The facet forms of each slab (but that of the common facet)
are positive at the vertices of C outside the common facet and at the vertices of the other slabs, and the facet forms of C (but that of the common facet) are positive at the vertices of the slab outside the common facet: at ε = 0 the vertices of the slab go into the relative interior of K_j by eq:grow. All these conditions are finitely many
strict inequalities for ε, solved by one continuous function ε(y) (on a compact set by one constant). So the union of C and the slabs is convex, its facets are those of C and of the slabs except the common ones, and the lattice does not depend on y.
FIDELITY. Polytopes are given by their cones in R⁵ (`Fam`: vertex vectors, facet forms, one incidence table, continuous coordinates), as in the paper. `Core` is the family X_y with the marked disjoint facets K_j; l_j is the facet form of K_j and σ the common scale, positive on X_y; the points of the hyperplane of K_j are
written c_j + ∑ x_k b_{j,k} with a continuous basis b_j of the space of directions ker σ ∩ ker l_j, so F_j - c_j = D_j and K_j - c_j = D'_j are bodies in R³, as in the definition of a slab. `SlabGrow` is the slab of the paper with eq:grow. The conclusion `ExtM` is the family with the pairwise disjoint facets F_j, in the
same hyperplanes l_j = 0. The hypotheses "F_j is in the relative interior of K_j" and "c_j is an inner point of F_j" are not needed (they are not used), S is any topological space (the paper: compact), and m ≥ 0 is any number. -/
theorem change {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {V U : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (U j)] {σ : S → EV 5} {l c : J → S → EV 5} {b : J → S → Fin 3 → EV 5} {D : ∀ j, S → V j → EV 3} {D' : ∀ j, S → U j → EV 3}
    (σr : ∀ a, Continuous fun y => σ y a) (cr : ∀ j a, Continuous fun y => c j y a) (br : ∀ j k a, Continuous fun y => b j y k a) (cl : ∀ j y, l j y ⬝ᵥ c j y = 0) (cs : ∀ j y, σ y ⬝ᵥ c j y = 1) (bl : ∀ j y k, l j y ⬝ᵥ b j y k = 0) (bs : ∀ j y k, σ y ⬝ᵥ b j y k = 0)
    (bi : ∀ j y, LinearIndependent ℝ (b j y)) (X : Core {f : S → ℝ | Continuous f} σ l fun y j v => c j y + ∑ k, D' j y v k • b j y k) (Q : ∀ j, SlabGrow (D j) (D' j)) : ExtM {f : S → ℝ | Continuous f} l fun y j v => c j y + ∑ k, D j y v k • b j y k := by
  classical
  by_cases neS : IsEmpty S
  · have all : ∀ h : S → ℝ, h ∈ {f : S → ℝ | Continuous f} := fun h => by have e : h = fun _ => 0 := funext fun y => (neS.false y).elim; rw [e]; exact continuous_const
    exact ⟨Σ j, V j, J, inferInstance, inferInstance, fun _ _ => 0, fun _ _ => 0, fun j w => w.1 = j, fun j v => ⟨j, v⟩, id, ⟨fun y => (neS.false y).elim, fun y => (neS.false y).elim, fun _ _ => all _, fun _ _ => all _⟩,
      fun y => (neS.false y).elim, fun y => (neS.false y).elim, fun j w => ⟨fun h => by obtain ⟨i, v⟩ := w; obtain rfl : i = j := h; exact ⟨v, rfl⟩, fun ⟨v, h⟩ => by rw [h]; rfl⟩,
      fun j a b h => eq_of_heq (Sigma.mk.inj h).2, fun i j n w h h' => n (h.symm.trans h')⟩
  rw [not_isEmpty_iff] at neS
  have X' := X
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, q5, σ0⟩ := X'
  refine growStepS (PT4.Jl.cont_cls S) σr X fun j => grow_of_slab (fun a => ?_) (cr j) (br j) (fun y h => ?_) (cl j) (cs j) (bl j) (bs j) (bi j) (Q j)
  · have := P.lr (f j) a; simpa only [q2] using this
  · obtain ⟨w, hw⟩ := (P.pol y).nz (f j)
    rw [q2, h, zero_dotProduct] at hw; exact lt_irrefl _ hw

end PL.M6.Change
