/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.GlobalConvexity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The uniform partition of the segments from 0 to y.
Apply `osc_steps` to (y, t) -> G_e(t y).

Notes on the statements. The number m does not depend on y. No cited theorem.

=== STATEMENTS
* `steps`: finitely many functions G_e in the class of the continuous semialgebraic functions on R^n, abs(G_e) <= 1, and eps > 0: there are ONE number m and functions u_0 = 0, .., u_m = 1 of the class such that for all y and all i < m the sum over e of abs(G_e(u_(i+1)(y) y) - G_e(u_i(y) y)) is at most 2 eps.
* `cu_max`, `cu_scl`: the class is closed under maximum and under y -> f(u(y) y).
* `cu_pp`: the positive part
-/

/-! # Marked facets exact: uniform partition

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Fp PT4.Jc PT4.Jl PT4.Jf PT4.Ca

set_option linter.unusedSectionVars false

namespace PT4.Cbf

open PT4.Cb

section

variable {s : Type} [Fintype s]

theorem cu_cls : FunCls (Cu s) := cd_cls _

theorem cu_max {f g : Rn s → ℝ} (hf : f ∈ Cu s) (hg : g ∈ Cu s) : (fun y => max (f y) (g y)) ∈ Cu s := by
  obtain ⟨c, a, a1, a2⟩ := hf
  obtain ⟨d, b, b1, b2⟩ := hg
  exact ⟨c.max d, _, a1.max b1, fun y => by simp only [a2, b2]⟩

/-- the positive part -/
theorem cu_pp {f : Rn s → ℝ} (hf : f ∈ Cu s) : (fun y => max (f y) 0) ∈ Cu s := cu_max hf (cls_zero cu_cls)

theorem cu_prod {ι : Type} (I : Finset ι) {f : ι → Rn s → ℝ} (h : ∀ i, f i ∈ Cu s) : (fun y => ∏ i ∈ I, f i y) ∈ Cu s := PT4.Jl.cls_prod cu_cls I _ fun i _ => h i

/-- the point u(y) y -/
def scl (u : Rn s → ℝ) (y : Rn s) : Rn s := ⟨fun i => u y * y.1 i, trivial⟩

theorem cu_crd (i : s) : (fun y : Rn s => y.1 i) ∈ Cu s := ⟨(continuous_apply i).comp continuous_subtype_val, _, DF.crd i, fun _ => rfl⟩

theorem cu_scl {u f : Rn s → ℝ} (hu : u ∈ Cu s) (hf : f ∈ Cu s) : (fun y => f (scl u y)) ∈ Cu s :=
  cd_pullD (φ := scl u) (fun i => cu_cls.mul _ hu _ (cu_crd i)) hf

/-- THE UNIFORM PARTITION on the segments from 0 to y: one number m of steps for all y -/
theorem steps {ι : Type} [Fintype ι] {G : ι → Rn s → ℝ} (hG : ∀ e, G e ∈ Cu s) (Gb : ∀ e y, |G e y| ≤ 1) {ε : ℚ} (e0 : 0 < ε) :
    ∃ (m : ℕ) (u : ℕ → Rn s → ℝ), (∀ i, u i ∈ Cu s) ∧ (∀ y, u 0 y = 0) ∧ (∀ y, u m y = 1) ∧ ∀ i < m, ∀ y, ∑ e, |G e (scl (u (i + 1)) y) - G e (scl (u i) y)| ≤ 2 * ε := by
  choose c a a1 a2 using hG
  have a3 : ∀ e z, a e z = G e ⟨z, trivial⟩ := fun e z => a2 e ⟨z, trivial⟩
  obtain ⟨m, u, u1, u2, -, u4, u5, u6⟩ := osc_steps (s := s) (S := Set.univ) (G := fun e z => a e fun i => z (.inr ()) * z (.inl i)) ((Dn.triv True).congr fun y => by simp)
    (fun e => (a1 e).comp fun i => (DF.crd _).mul (DF.crd _)) (fun e z => by rw [a3]; exact Gb e _)
    (fun e => by
      have : (fun p : Rn s × ℝ => cu (fun e z => a e fun i => z (.inr ()) * z (.inl i)) Set.univ e p.1 p.2) = fun p => G e ⟨fun i => p.2 * p.1.1 i, trivial⟩ := funext fun p => a3 e _
      rw [this]
      exact (c e).comp (Continuous.subtype_mk (continuous_pi fun i => continuous_snd.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))) _)) e0
  refine ⟨m, u, fun i => ⟨u1 i, u2 i⟩, u4, u5, fun i hi y => ?_⟩
  have := u6 i hi y
  simp only [Jm, cu, Sum.elim_inl, Sum.elim_inr, a3] at this
  exact this

end

end PT4.Cbf
