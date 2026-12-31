/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.MatrixProduct
public import Library.MarkedFacetsExact.Statements
public import Library.MarkedMixCompact.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only a part of the facts of the argument that follows. The other facts are in other files of `Library/`, or no theorem of this repository uses them.

The slab from a null-homotopic frame map, every dimension.
S is any set, F a class of functions S -> R that is closed under +, *, 1/f for f without zero, and holds the constant algebraic numbers (`FunCls F`). A BODY is `Fam F x l Z`: for each y in S the vectors x y w (w in W) are the vertex rays and the forms l y f (f in Phi) the facets of one pointed full-dimensional polyhedral cone in R^n, each ray and each facet listed once, all entries in F, and l y f is 0 at x y w exactly if Z f w; the table Z does not depend on y. `Slab F h D D'`: there is a body in R^(n+1) = R x R^n with one facet {first coordinate 0} that carries the vectors D, a disjoint facet {first coordinate = h} that carries the vectors D', and entries in F. `Good F h T`: T_1, .., T_n are a basis of R^n, positive for h, with entries in F. `On Z T w`: w is on all facets of the set T; so T stands for a FACE. `CrnX L v`: faces phi_0 <= .. <= phi_D in the list L with v_i not in phi_i and v_i in phi_k for i < k: a vertex flag. `NullG`, `CD`, `CDT`: see `Library/MarkedFacesEveryDim/MatrixProduct.lean`; `cfD`, `bmD`: see `Library/MarkedFacesEveryDim/FlagChange.lean`.
Let D >= 2, with vectors in R^(D+1), so the body is a cone over a D-polytope.
 `slab_null`: S semialgebraic, not empty; two bodies over S, x with the vertex flag v and x' with the vertex flag v'; h csa and positive on both; the frame of x' at v' is the frame of x at v times M(y), and M is null-homotopic among the invertible D x D matrices, by a csa homotopy. Then x and x' are slab-equivalent, with csa entries. `slab_null_cs`: the same with the classes CsF S, CsG S (they are equal to CD S, CDT S on a semialgebraic set).
 `slabRnD`: over S = R^k any two bodies with one table each are slab-equivalent; no flag and no matrix is named. This is `SlabRn` for 4-polytopes with R^(D+1) for R^4; `bridge_three`: at D = 3 it is that statement, by rfl.
A vertex flag gives sets of facets T_i with faces phi_i (`crn_flag`; T_(D+1) is empty: the whole body). By `flag_slab` x is slab-equivalent to the simplex of the x_(v_i), and x' to the simplex of the x'_(v'_i). By `ep_null` M is a product; by `slab_fr` the two simplices are slab-equivalent. Slab-equivalence is symmetric and transitive Over R^k: take simplices by `simplex_ex`. The relative frame matrix is M_ij = (dual vector of T_i applied to b'_j) h(T_i) (`rfM`): the frame vector b'_j is in ker h, its coordinates c_i on T_i / h(T_i) have sum 0, so b'_j = sum over i >= 1 of c_i b_i. M is invertible, because the b'_j are independent; it is csa; by `null_univ` it is null-homotopic.

Notes on the statements. The hypothesis on L says only that each face of the list is cut out by facets of the body; it holds for the face list of a polytope. The base set may be disconnected; then M null-homotopic means one constant K for all parts.
Here csa means continuous and semialgebraic, with real algebraic coefficients.

=== STATEMENTS
* `crn_flag`: the vertex flag `CrnX` of a list of faces is a flag of facet sets
* `rfM`: the relative frame matrix of two simplices
* `SlabRnD`: the statement `SlabRn` for 4-polytopes, with EV (D+1) for EV 4
* `slabRnD`: **SLABS OVER R^k**: any two bodies with one table each and one positive form are slab-equivalent
-/

/-! # Marked faces every dim: slab from frames

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

namespace PT4.De

open PT4.Dm

open PT4.Jc (FunCls CD CDT cdt_cls Dn)

open PT4.Jf (cd_cls CsF CsG csF_eq csG_eq)

open PT4.Jl (CV Fam Slab cls_dot cls_sub)

open PT4.NocE (On)

open PT4.Dma.C1 (NullG nr)

open PT4.Mx (CrnX)

variable {D n : ℕ}

/-- the vertex flag `CrnX` of a list of faces is a flag of facet sets -/
theorem crn_flag {W Φ : Type} {Z : Φ → W → Prop} {L : Set (Set W)} (hL : ∀ A ∈ L, ∃ T : Set Φ, ∀ w, w ∈ A ↔ On Z T w) {v : Fin (D + 1) → W} (c : CrnX L v) :
    ∃ T : ℕ → Set Φ, (∀ j, T (j + 1) ⊆ T j) ∧ ∀ i : Fin (D + 1), On Z (T (i.1 + 1)) (v i) ∧ ¬ On Z (T i.1) (v i) := by
  obtain ⟨φ, f1, f2, f3⟩ := c
  let T : ℕ → Set Φ := fun j => {f | ∃ h : j < D + 1, ∀ w ∈ φ ⟨j, h⟩, Z f w}
  have key : ∀ (i : Fin (D + 1)) w, On Z (T i.1) w ↔ w ∈ φ i := fun i w => by
    refine ⟨fun H => ?_, fun H f ⟨_, hf⟩ => hf w H⟩
    obtain ⟨T0, h0⟩ := hL _ (f1 i)
    exact (h0 w).2 fun f hf => H f ⟨i.2, fun u hu => (h0 u).1 hu f hf⟩
  refine ⟨T, fun j f ⟨h, hf⟩ => ⟨by omega, fun w hw => hf w ((f3 ⟨j, by omega⟩ ⟨j + 1, h⟩ (Fin.lt_def.2 (Nat.lt_succ_self j))).1 hw)⟩, fun i => ⟨?_, fun H => f2 i ((key i _).1 H)⟩⟩
  by_cases q : i.1 + 1 < D + 1
  · exact (key ⟨i.1 + 1, q⟩ _).2 (f3 i ⟨i.1 + 1, q⟩ (Fin.lt_def.2 (Nat.lt_succ_self _))).2
  · rintro f ⟨h, -⟩; exact absurd h q

section

variable {S : Type} {F : Set (S → ℝ)} {h : S → EV (D + 1)} {T T' : S → Fin (D + 1) → EV (D + 1)}

/-- the relative frame matrix of two simplices -/
noncomputable def rfM (h : S → EV (D + 1)) (T T' : S → Fin (D + 1) → EV (D + 1)) : S → Matrix (Fin D) (Fin D) ℝ := fun y => Matrix.of fun i j => (PT4.Jl.dl T y i.succ ⬝ᵥ cfD h T' y j) * (h y ⬝ᵥ T y i.succ)

theorem cfD_h (G : PT4.Jl.Good F h T) (y i) : h y ⬝ᵥ cfD h T y i = 0 := by
  have n1 : ∀ i, h y ⬝ᵥ nr (h y) (T y) i = 1 := fun i => by unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (G.pos y i).ne']
  unfold cfD; rw [dotProduct_sub, n1, n1, sub_self]

theorem rfM_e (G : PT4.Jl.Good F h T) (G' : PT4.Jl.Good F h T') : cfD h T' = bmD (cfD h T) (rfM h T T') := by
  funext y j
  let c : Fin (D + 1) → ℝ := fun i => (PT4.Jl.dl T y i ⬝ᵥ cfD h T' y j) * (h y ⬝ᵥ T y i)
  have e1 : cfD h T' y j = ∑ i, c i • nr (h y) (T y) i := by
    conv_lhs => rw [G.exp' y (cfD h T' y j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold nr; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (G.pos y i).ne', mul_one]
  have e2 : ∑ i, c i = 0 := by
    have := cfD_h G' y j
    rw [G.exp' y (cfD h T' y j), dotProduct_sum] at this
    simpa only [dotProduct_smul, smul_eq_mul] using this
  rw [Fin.sum_univ_succ] at e1 e2
  rw [e1]
  show _ = ∑ i : Fin D, c i.succ • (nr (h y) (T y) i.succ - nr (h y) (T y) 0)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [eq_neg_of_add_eq_zero_left e2, neg_smul]; abel

theorem rfM_det (G : PT4.Jl.Good F h T) (G' : PT4.Jl.Good F h T') (y : S) : (rfM h T T' y).det ≠ 0 := fun q => by
  obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  refine z0 (funext fun a => ?_)
  have e1 : ∑ j, z j • cfD h T' y j = 0 := by
    rw [rfM_e G G']
    simp only [bmD, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul]
    have : ∑ j, z j * rfM h T T' y i j = 0 := by
      have := congrFun hz i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, zero_smul]
  have e2 : ∀ j, PT4.Jl.dl T' y a.succ ⬝ᵥ cfD h T' y j = if j = a then (h y ⬝ᵥ T' y a.succ)⁻¹ else 0 := fun j => by
    unfold cfD nr
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, G'.dual, G'.dual, ite_eq_right (Fin.succ_ne_zero a), smul_zero, sub_zero]
    by_cases r : j = a
    · subst r; simp
    · rw [ite_eq_right r, ite_eq_right fun z => r (Fin.succ_injective _ z).symm, smul_zero]
  have e3 := congrArg (PT4.Jl.dl T' y a.succ ⬝ᵥ ·) e1
  simp only [dotProduct_sum, dotProduct_smul, e2, smul_eq_mul, mul_ite, mul_zero, dotProduct_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e3
  exact (mul_eq_zero.1 e3).resolve_right (inv_ne_zero (G'.pos y _).ne')

theorem rfM_c (hF : FunCls F) (hh : CV F h) (G : PT4.Jl.Good F h T) (G' : PT4.Jl.Good F h T') (i j) : (fun y => rfM h T T' y i j) ∈ F := by
  have r1 : ∀ {T : S → Fin (D + 1) → EV (D + 1)}, PT4.Jl.Good F h T → ∀ i, CV F fun y => nr (h y) (T y) i := fun {T} G i =>
    CV.smul hF (hF.inv _ (CV.dot hF hh (G.cl i)) fun y => (G.pos y i).ne') (G.cl i)
  exact hF.mul _ (CV.dot hF ((G.fam hF).lr i.succ) (CV.sub hF (r1 G' j.succ) (r1 G' 0))) _ (CV.dot hF hh (G.cl i.succ))

end

/-- the statement `PT4.Cb.SlabRn` with EV (D+1) for EV 4 -/
def SlabRnD (D : ℕ) : Prop := ∀ (s : Type) [Fintype s] (V V' : Type) [Fintype V] [Fintype V'] (x : PT4.Cb.Rn s → V → EV (D + 1)) (x' : PT4.Cb.Rn s → V' → EV (D + 1)) (h : PT4.Cb.Rn s → EV (D + 1)),
  PT4.Cb.OneT (PT4.Cb.Cu s) x → PT4.Cb.OneT (PT4.Cb.Cu s) x' → CV (PT4.Cb.Cu s) h → (∀ y v, 0 < h y ⬝ᵥ x y v) → (∀ y v, 0 < h y ⬝ᵥ x' y v) → Slab (PT4.Cb.Cu s) h x x'

/-- **SLABS OVER R^k**: any two bodies with one table each and one positive form are slab-equivalent -/
theorem slabRnD (hD : 2 ≤ D) : SlabRnD D := by
  intro s _ V V' _ _ x x' h ⟨Φ, _, l, Z, P⟩ ⟨Φ', _, l', Z', P'⟩ hh h0 h0'
  have ne : Nonempty (Set.univ : Set (s → ℝ)) := ⟨⟨0, trivial⟩⟩
  have hF := cd_cls (Set.univ : Set (s → ℝ))
  have hn : 2 ≤ D + 1 := by omega
  obtain ⟨ρ, G, t⟩ := simplex_ex hF hn hh P h0
  obtain ⟨ρ', G', t'⟩ := simplex_ex hF hn hh P' h0'
  have N := null_univ (rfM_c hF hh G G') (rfM_det G G')
  exact (t.trans hF hn hh (slab_fr hF (by omega) hh G G' (ep_null hD ((Dn.triv True).congr fun _ => by simp) N) (rfM_e G G'))).trans hF hn hh (t'.symm hF hh)

end PT4.De
