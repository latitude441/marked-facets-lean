/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.Logic.Relation
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Group
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Tactic.Abel
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Order.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Even
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Logic.Function.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file has one fact on finite cones.

(A finite cone.) Let `g_1, ..., g_n` be vectors and `x` a vector such that each linear form that is `≥ 0` on all `g_i` is `≥ 0` at `x`. Then `x = ∑ c_i g_i` with `c_i ≥ 0`. Induction on `n`. If the claim holds for `x` and `g_2, ..., g_n`, stop. Else a form `ψ` is `≥ 0` on `g_2, ..., g_n` and `ψ(x) < 0`, so `ψ(g_1) < 0`. Project along `g_1` onto the kernel of `ψ`: `π(v) = v - ψ(v)/ψ(g_1) g_1`. If `φ ≥ 0` on `π(g_2), ..., π(g_n)`, then `φ∘π ≥ 0` on all `g_i`, so `φ(π(x)) ≥ 0`. By induction `π(x) = ∑_(i ≥ 2) c_i π(g_i)`, so `x = ∑_(i ≥ 2) c_i g_i + c_1 g_1` with `c_1 = (ψ(x) - ∑ c_i ψ(g_i))/ψ(g_1) ≥ 0`.

=== STATEMENTS
* farkas : Let V be a real vector space, n a natural number, g_1, ..., g_n vectors of V and x in V. If each linear form on V that is >= 0 at all g_i is >= 0 at x, then x is a sum of c_i g_i with real numbers c_i >= 0.
-/

/-! # Polytopes: aux hsccuts

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset

open Finset

open Finset

open Finset

open Finset

open Finset

namespace HSCCUTS

/-! ### a finite cone is the set of the points where all forms `≥ 0` on its generators are `≥ 0` -/
theorem farkas {V : Type*} [AddCommGroup V] [Module ℝ V] : ∀ (n : ℕ) (g : Fin n → V) (x : V), (∀ ψ : V →ₗ[ℝ] ℝ, (∀ i, 0 ≤ ψ (g i)) → 0 ≤ ψ x) →
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • g i := by
  intro n
  induction n with
  | zero =>
    intro g x h
    refine ⟨0, fun i => i.elim0, ?_⟩
    rw [Fin.sum_univ_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro ψ
    have h1 := h ψ fun i => i.elim0
    have h2 := h (-ψ) fun i => i.elim0
    rw [LinearMap.neg_apply] at h2
    linarith
  | succ n ih =>
    intro g x h
    by_cases h0 : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ i : Fin n, 0 ≤ ψ (g i.succ)) → 0 ≤ ψ x
    · obtain ⟨c, hc, hx⟩ := ih (fun i => g i.succ) x h0
      refine ⟨Fin.cons 0 c, fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simpa using hc i
      · rw [Fin.sum_univ_succ]; simpa using hx
    · push Not at h0
      obtain ⟨ψ, h1, h2⟩ := h0
      have ha : ψ (g 0) < 0 := by
        by_contra h3
        push Not at h3
        exact absurd (h ψ fun i => Fin.cases h3 h1 i) (not_le.2 h2)
      let π : V →ₗ[ℝ] V := LinearMap.id - ((ψ (g 0))⁻¹ • ψ).smulRight (g 0)
      have hπ : ∀ v, π v = v - ((ψ (g 0))⁻¹ * ψ v) • g 0 := fun v => by simp [π]
      obtain ⟨c, hc, hx⟩ := ih (fun i => π (g i.succ)) (π x) fun φ hφ => by
        refine h (φ ∘ₗ π) fun i => ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [LinearMap.comp_apply, hπ, inv_mul_cancel₀ ha.ne, one_smul, sub_self, map_zero]
        · exact hφ i
      refine ⟨Fin.cons ((ψ (g 0))⁻¹ * (ψ x - ∑ i, c i * ψ (g i.succ))) c, fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · rw [Fin.cons_zero]
          have h3 : 0 ≤ ∑ i, c i * ψ (g i.succ) := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (h1 i)
          exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ha.le) (by linarith)
        · simpa using hc i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        simp only [hπ, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] at hx
        have h4 : ∑ i, c i * ((ψ (g 0))⁻¹ * ψ (g i.succ)) = (ψ (g 0))⁻¹ * ∑ i, c i * ψ (g i.succ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h4] at hx
        rw [mul_sub, sub_smul]
        have h5 : x = ∑ i, c i • g i.succ - ((ψ (g 0))⁻¹ * ∑ i, c i * ψ (g i.succ)) • g 0 + ((ψ (g 0))⁻¹ * ψ x) • g 0 := by rw [← hx]; abel
        conv_lhs => rw [h5]
        abel

end HSCCUTS

open Finset
