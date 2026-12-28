/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Sum.Order
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.Sigma
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Even
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Periodic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Ring.Commute
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Multiset.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Function.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Batteries.Tactic.OpenPrivate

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
