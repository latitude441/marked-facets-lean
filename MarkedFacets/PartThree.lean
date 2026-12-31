/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.CollaredPolytope
public import MarkedFacets.ConesApart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, parts (3) and (4) of the proof of (∗): the fans with the collars, and the straight family

PRINTED (end of part (3)): "This fills the box B_j(y) with the cell F'_j = c_j + r'D_j, r' = r/s, with its collar, and with simplices. The division of the boundary of B is the one that we take in (2), so this filling can replace the cones inside B_j(y) in the fans of (2). The resulting fans satisfy the conditions of a straight family for the systems (F'_1, …, F'_m), except that the frusta of the collars still have to be divided into simplices. We do this in (4)."
PRINTED (end of part (4)): "The result is a straight family for F."

HAND PROOF
(c) The configuration with its path of frames has an extension, that is, a family of polytopes in ℝ × ℝ⁴ with one table and with the F_j as marked facets (`extM_of_cfg`, put together from library theorems). After stackings (library theorem `stack`) each unmarked facet has independent vertices. Put a frustum with the factor r on each marked facet (module CollaredPolytope) and project from the point (1, 0) (module FaceFan). This gives a complete fan at each y. Its rays are the old vertices and the points c_j + r(p_jv - c_j), which are continuous in y; its table is constant. The cones of full dimension are the cones over the facets: the cone over F'_j = c_j + r(F_j - c_j), one frustum between F'_j and F_j over each 2-face, and simplicial cones. In the coordinates N_j(y) (the frame at the end of the path) F'_j is a body with the origin inside and with triangles as 2-faces. So all conditions of `CollarFan` hold, with ϱ_j = 1/r - 1.
(d) Take r = 1/2. By (1.3) the cones over the F_j meet only in 0 (module ConesApart), so `growth_straight_of_system` gives the straight family for the F_j.

FIDELITY
* `part_three` has the conclusion of part (3), the fans with the collars, for each r' = r in (0, 1), with a collar from F'_j to F_j and thus of the constant width 1/r - 1 > 0. The print has one r' and a width with a positive lower bound.
* THE ROUTE IS NOT THE PRINTED ONE. The print makes the fans from boxes and slabs and then proves (∗). Here the fans come from an extension that the library proves first by another way. So `part_three` does not give a second, independent proof of (∗). The boxes B_j(y), the slab with the width formula 1 + ϱ = 2sN/(s + 1) and the replacement in the fans of (2) are not formalized as steps.
* `Cfg` is the normal form of the paper: the chart σ = 1 with the origin p = the mean of the c_j, the inequalities (1.3), 2-faces that are triangles. `Hom4` has two parts: the null-homotopy of the joint frame map, with the ends normalized, and for each j a slab from the body F_j to its box (the field `sl`). The print proves in part (3), from the proof of Theorem F, that there is such a slab; here it is a hypothesis of `part_three` and of `straight_of_cfg`. `straight_of_null` starts from the family itself and has no hypothesis about slabs: it gets `Cfg` and `Hom4` from the library theorem `start_of`; there the bodies are the triangulated bodies of the reduction, not the F_j of the given family.
* S is compact, Hausdorff and not empty, and there are at least two marked facets. Dimension 4, as in Section 10.
* The statement (∗) itself is `MarkedFacets.Remarks.star` (module CompactFamilies of the repository).

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the text of the paper.
* `part_three` WEAKER than part (3): the conclusion is at least the printed one, but the slab from each body to its box is a hypothesis.
* `straight_of_cfg` WEAKER than the end of part (4), for the same reason.
* `straight_of_null` WEAKER: the straight family is for a new system p. The only stated link to the given family is that an extension for p gives an extension for the given family. It does not say that p is the given system if its 2-faces are triangles.
-/

open Module Matrix Filter Topology

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

set_option linter.unusedSectionVars false

/-- the space of the chart, with its norm -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section body

variable {V F : Type} [Fintype V] [AddCommGroup F] [Module ℝ F]

theorem Body3.smul {d : V → F} {T : Set (Finset V)} {h : Finset V → F →ₗ[ℝ] ℝ} (K : Body3 d 0 T h) {ρ : ℝ} (ρ0 : 0 < ρ) : Body3 (fun a => ρ • d a) 0 T (fun B => ρ⁻¹ • h B) := by
  have e : ∀ B x, (ρ⁻¹ • h B) (ρ • x - 0) = h B (x - 0) := fun B x => by
    rw [sub_zero, sub_zero, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ ρ0.ne']
  refine ⟨K.ne, K.three, K.vert, fun B hB a => by rw [e]; exact K.form B hB a, fun B hB => ?_, fun x => ?_⟩
  · refine affineIndependent_iff.2 fun s w h1 h2 => affineIndependent_iff.1 (K.tri B hB) s w h1 ?_
    refine smul_right_injective _ ρ0.ne' ?_
    show ρ • _ = ρ • (0 : F)
    rw [smul_zero, Finset.smul_sum, ← h2]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  · have : x = ρ • (ρ⁻¹ • x) := (smul_inv_smul₀ ρ0.ne' x).symm
    rw [this]; simp only [e]; rw [← K.hull, hull_iff, hull_iff]
    refine exists_congr fun l => and_congr_right fun _ => and_congr_right fun _ => ?_
    have k : ∑ a, l a • ρ • d a = ρ • ∑ a, l a • d a := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
    rw [k]; exact (smul_right_injective _ ρ0.ne').eq_iff

end body

/-- the triangles of the table of a body -/
def Tri {U Φ : Type} (Z : Φ → U → Prop) : Set (Finset U) := {B | ∃ A, ∀ v, v ∈ B ↔ Z A v}

/-- the affine form of the 2-face with the triangle `B`, in the coordinates of the hyperplane -/
noncomputable def triForm {U Φ F : Type} [AddCommGroup F] [Module ℝ F] (m : Φ → EV 4) (Z : Φ → U → Prop) (c : EV 4) (N : F →ₗ[ℝ] EV 4) (B : Finset U) : F →ₗ[ℝ] ℝ :=
  if h : ∃ A, ∀ v, v ∈ B ↔ Z A v then (-(m h.choose ⬝ᵥ c)⁻¹) • dotL (m h.choose) ∘ₗ N else 0

/-- a body of the configuration in the coordinates of its hyperplane. Hand proof: (c) of the first comment. -/
theorem body_of {U Φ F : Type} [Fintype U] [Fintype Φ] [Nonempty Φ] [AddCommGroup F] [Module ℝ F] {p : U → EV 4} {m : Φ → EV 4} {Z : Φ → U → Prop} (P : Pol p m) (tb : ∀ A v, m A ⬝ᵥ p v = 0 ↔ Z A v) (tri : ∀ A, {v | Z A v}.ncard = 3)
    (hv : ∀ v, ∃ A, Z A v) (li : ∀ A, LinearIndependent ℝ fun v : {v // m A ⬝ᵥ p v = 0} => p v.1) {φ c : EV 4} (one : ∀ v, φ ⬝ᵥ p v = 1) (oc : φ ⬝ᵥ c = 1) (inn : ∀ A, 0 < m A ⬝ᵥ c)
    {N : F →ₗ[ℝ] EV 4} (ni : Function.Injective N) (kN : ∀ x, φ ⬝ᵥ x = 0 ↔ ∃ z, N z = x) {d : U → F} (hd : ∀ v, c + N (d v) = p v) : Body3 d 0 (Tri Z) (triForm m Z c N) := by
  have mk : ∀ A, ∃ B : Finset U, ∀ v, v ∈ B ↔ Z A v := fun A => ⟨Finset.univ.filter (Z A), fun v => by simp⟩
  have val : ∀ (B : Finset U) A, (∀ v, v ∈ B ↔ Z A v) → ∀ x, triForm m Z c N B x = -(m A ⬝ᵥ N x) / (m A ⬝ᵥ c) := fun B A hA x => by
    have h : ∃ A, ∀ v, v ∈ B ↔ Z A v := ⟨A, hA⟩
    have q : h.choose = A := by
      obtain ⟨t, ht⟩ := P.kf A (m h.choose) fun v hv => (tb _ _).2 ((h.choose_spec v).1 ((hA v).2 ((tb _ _).1 hv)))
      exact P.jf _ _ t ht
    unfold triForm
    rw [dite_eq_left h, LinearMap.smul_apply, LinearMap.comp_apply, dotL_apply, q, smul_eq_mul]
    ring
  have Nd : ∀ v, N (d v) = p v - c := fun v => by rw [← hd v]; abel
  have fm : ∀ (B : Finset U) A, (∀ v, v ∈ B ↔ Z A v) → ∀ v, triForm m Z c N B (d v) = 1 - (m A ⬝ᵥ p v) / (m A ⬝ᵥ c) := fun B A hA v => by
    rw [val B A hA, Nd, dotProduct_sub]; have := (inn A).ne'; field_simp; ring
  refine ⟨?_, ?_, fun v => ?_, ?_, ?_, fun x => ?_⟩
  · obtain ⟨A⟩ := ‹Nonempty Φ›; obtain ⟨B, hB⟩ := mk A; exact ⟨B, A, hB⟩
  · rintro B ⟨A, hA⟩
    rw [← tri A, ← Set.ncard_coe_finset]; congr 1; ext v; exact hA v
  · obtain ⟨A, hA⟩ := hv v; obtain ⟨B, hB⟩ := mk A; exact ⟨B, ⟨A, hB⟩, (hB v).2 hA⟩
  · rintro B ⟨A, hA⟩ v
    rw [sub_zero, fm B A hA]
    refine ⟨by have := div_nonneg (P.nn A v) (inn A).le; linarith, ?_⟩
    rw [hA, ← tb, sub_eq_self, div_eq_zero_iff, or_iff_left (inn A).ne']
  · rintro B ⟨A, hA⟩
    have li' : LinearIndependent ℝ fun v : B => p v := (li A).comp (fun v : B => ⟨v.1, (tb _ _).2 ((hA _).1 v.2)⟩) fun v w h => Subtype.ext (congrArg (fun u => u.1) h)
    refine affineIndependent_iff.2 fun s w h1 h2 => linearIndependent_iff'.1 li' s w ?_
    have : ∀ v ∈ s, w v • p v = w v • c + N (w v • d v) := fun v _ => by rw [map_smul, ← smul_add, hd]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_smul, h1, zero_smul, zero_add, ← map_sum, h2, map_zero]
  · rw [sub_zero]; constructor
    · rintro hx B ⟨A, hA⟩
      obtain ⟨l, l0, l1, rfl⟩ := (hull_iff _).1 hx
      rw [map_sum, ← l1]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [map_smul, smul_eq_mul, fm B A hA]
      have := mul_nonneg (l0 v) (div_nonneg (P.nn A v) (inn A).le); linarith
    · intro hx
      obtain ⟨b, b0, hb⟩ := P.comp (c + N x) fun A => by
        obtain ⟨B, hB⟩ := mk A
        have := hx B ⟨A, hB⟩
        rw [val B A hB, div_le_one (inn A)] at this
        rw [dotProduct_add]; linarith
      have b1 : ∑ v, b v = 1 := by
        have := congrArg (φ ⬝ᵥ ·) hb
        simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, one, oc, (kN _).2 ⟨x, rfl⟩, smul_eq_mul, mul_one, add_zero] at this
        exact this.symm
      refine (hull_iff _).2 ⟨b, b0, b1, ni ?_⟩
      have : ∑ v, b v • p v = c + N (∑ v, b v • d v) := by
        rw [map_sum, ← one_smul ℝ c, ← b1, Finset.sum_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by rw [map_smul, ← smul_add, hd]
      rw [this] at hb; exact add_left_cancel hb

/-- the projection of `ℝ × ℝ^4` along the first axis -/
noncomputable def prj : EV 5 →ₗ[ℝ] E4 := (WithLp.linearEquiv 2 ℝ (EV 4)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.succ : Fin 4 → Fin 5)

theorem prj_up (t : ℝ) (v : EV 4) : prj (up t v) = WithLp.toLp 2 v := by
  show WithLp.toLp 2 (Fin.tail (up t v)) = _; rw [up_tail]

theorem prj_ker (z : EV 5) : prj z = 0 ↔ ∃ t : ℝ, z = t • up 1 (0 : EV 4) := by
  constructor
  · intro h
    have h' : Fin.tail z = 0 := congrArg WithLp.ofLp h
    refine ⟨z 0, ?_⟩
    conv_lhs => rw [← up_eta z]
    rw [up_smul, h', mul_one, smul_zero]
  · rintro ⟨t, rfl⟩; rw [map_smul, prj_up]; simp

theorem prj_surj : Function.Surjective prj := fun x => ⟨up 0 x.ofLp, prj_up _ _⟩

section config

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4} {P : J → I × S → M4} {y0 : S}

/-- a configuration with a path has an extension: the library theorems `smallExt_all`, `move`, `stack`, `fanOf`, `push`, `weld`, put together as in the proof of `PT4.JqBd.extC_of` -/
theorem extM_of_cfg [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (N4 : Hom4 p φ c P y0) : ExtM (Cn S) (lf φ a) fun y j v => up 1 (p y j v) := by
  obtain ⟨r0, r00, h0⟩ := smallExt_all _ J U Φ p m Z φ a c P y0 J2 C N4
  obtain ⟨r1, r10, h1⟩ := move _ J U Φ p m Z φ a c P y0 C N4
  set r := min (r0 / 2) r1 with hr
  have rp : 0 < r := lt_min (half_pos r00) r10
  obtain ⟨τ, Ψ, G, t0, t1, iso, lin, g1, g2⟩ := h1 r rp (min_le_right _ _)
  have rr : (1 + τ) * r ≤ r0 := by have : r ≤ r0 / 2 := min_le_left _ _
                                   nlinarith
  obtain ⟨⟨m', C'⟩, X⟩ := h0 ((1 + τ) * r) (by positivity) rr
  have fan := fanOf _ J U Φ _ _ _ _ _ _ J2 C' (stack _ J _ _ _ X)
  have str := push _ J U Φ _ _ Z Ψ G fan (fun y j => C'.inj y j) (fun y j v => C'.nec y j v) iso lin fun y j => C'.inC y j
  refine PT4.JqE.weld _ J U Φ p m Z φ a c τ J2 C t0 ?_
  have e1 : (fun (y : S) j v => G y j *ᵥ sm p c P y0 ((1 + τ) * r) y j v) = hc p c (1 + τ) := by
    funext y j v
    rw [sm_hc N4]; unfold hc
    rw [mulVec_add, mulVec_smul, mulVec_sub, g1, g2]
  have e2 : (fun j (y : S) => G y j *ᵥ c j y0) = c := by funext j y; exact g1 y j
  rw [e1, e2] at str
  exact str

/-- the linear map `N_j(y)` from `ℝ³` onto the directions of the hyperplane of `F_j`: its columns are the frame at the end of the path -/
noncomputable def fN (P : J → I × S → M4) (j : J) (y : S) : (Fin 3 → ℝ) →ₗ[ℝ] EV 4 where
  toFun z := P j (1, y) *ᵥ up 0 z
  map_add' z z' := by rw [← mulVec_add, up_add, add_zero]
  map_smul' t z := by rw [RingHom.id_apply, ← mulVec_smul, up_smul, mul_zero]

theorem fN_inj (N4 : Hom4 p φ c P y0) (j : J) (y : S) : Function.Injective (fN P j y) := fun z z' h => by
  have := mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (N4.dt j (1, y)).isUnit) h
  exact (up_inj this).2

theorem fN_ker (C : Cfg p m Z φ a c) (N4 : Hom4 p φ c P y0) (j : J) (y : S) (x : EV 4) : φ j y ⬝ᵥ x = 0 ↔ ∃ z, fN P j y z = x := by
  have hP : IsUnit (P j (1, y)).det := (N4.dt j _).isUnit
  have e : ∀ w, φ j y ⬝ᵥ (P j (1, y) *ᵥ w) = w 0 := fun w => by rw [dotProduct_mulVec, N4.ph C, single_dotProduct, one_mul]
  constructor
  · intro h
    have q : P j (1, y) *ᵥ ((P j (1, y))⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec]
    refine ⟨Fin.tail ((P j (1, y))⁻¹ *ᵥ x), ?_⟩
    have z : ((P j (1, y))⁻¹ *ᵥ x) 0 = 0 := by have := e ((P j (1, y))⁻¹ *ᵥ x); rw [q, h] at this; exact this.symm
    have k : up 0 (Fin.tail ((P j (1, y))⁻¹ *ᵥ x)) = (P j (1, y))⁻¹ *ᵥ x := by
      conv_rhs => rw [← up_eta ((P j (1, y))⁻¹ *ᵥ x), z]
    show P j (1, y) *ᵥ up 0 _ = x
    rw [k, q]
  · rintro ⟨z, rfl⟩
    show φ j y ⬝ᵥ (P j (1, y) *ᵥ up 0 z) = 0
    rw [e, up_zero]

/-- the vertices of the body `F_j` in the coordinates of `N_j(y)`, with the origin `c_j` -/
noncomputable def fd (p : S → ∀ j, U j → EV 4) (c : J → S → EV 4) (P : J → I × S → M4) (j : J) (y : S) (v : U j) : Fin 3 → ℝ := Fin.tail ((P j (1, y))⁻¹ *ᵥ (p y j v - c j y))

theorem fd_eq (C : Cfg p m Z φ a c) (N4 : Hom4 p φ c P y0) (j : J) (y : S) (v : U j) : c j y + fN P j y (fd p c P j y v) = p y j v := by
  obtain ⟨z, hz⟩ := (fN_ker C N4 j y (p y j v - c j y)).1 (by rw [dotProduct_sub, C.one, C.oc, sub_self])
  have : fd p c P j y v = z := by
    unfold fd; rw [← hz]
    show Fin.tail ((P j (1, y))⁻¹ *ᵥ (P j (1, y) *ᵥ up 0 z)) = z
    rw [mulVec_mulVec, nonsing_inv_mul _ (N4.dt j _).isUnit, one_mulVec, up_tail]
  rw [this, hz]; abel

/-- the same map into the space with the norm -/
noncomputable def eN (P : J → I × S → M4) (j : J) (y : S) : (Fin 3 → ℝ) →ₗ[ℝ] E4 := (WithLp.linearEquiv 2 ℝ (EV 4)).symm.toLinearMap ∘ₗ fN P j y

theorem eN_apply (j : J) (y : S) (z : Fin 3 → ℝ) : eN P j y z = WithLp.toLp 2 (fN P j y z) := rfl

/-- the form `φ_j`, the hyperplane of `F_j` is `φ_j = 1` -/
noncomputable def eg (φ : J → S → EV 4) (j : J) (y : S) : E4 →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (φ j y))

theorem eg_apply (j : J) (y : S) (x : E4) : eg φ j y x = φ j y ⬝ᵥ x.ofLp := by
  show inner ℝ (WithLp.toLp 2 (φ j y)) x = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- the triangles' forms -/
noncomputable def eh (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (c : J → S → EV 4) (P : J → I × S → M4) (j : J) (y : S) (B : Finset (U j)) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := triForm (m y j) (Z j) (c j y) (fN P j y) B

/-- **The end of part (3) of the proof of (∗): the fans with the collars.** Source: "This fills the box B_j(y) with the cell F'_j = c_j + r'D_j, r' = r/s, with its collar, and with simplices. … The resulting fans satisfy the conditions of a straight family for the systems (F'_1, …, F'_m), except that the frusta of the collars still have to be divided into simplices."
Hand proof: (a) to (c) of the first comment. Fidelity: see the first comment: the statement holds for each `r' = r` in (0, 1), and the collar ends at `F_j`. -/
theorem part_three [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (N4 : Hom4 p φ c P y0) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    ∃ (W : Type) (_ : Fintype W) (e o : ∀ j, U j → W) (𝒦 : Set (Set W)) (u : S → W → E4), (∀ w, Continuous fun y => u y w) ∧ (∀ y j v, u y (o j v) = WithLp.toLp 2 (p y j v)) ∧
      ∀ y, CollarFan e o (fun j => Tri (Z j)) 𝒦 (u y) (fun j => WithLp.toLp 2 (c j y)) (fun j => (eg φ j y).toLinearMap) (fun j => eN P j y) (fun j v => r • fd p c P j y v) (fun j B => r⁻¹ • eh m Z c P j y B) (fun _ => r⁻¹ - 1) := by
  obtain ⟨W, Ψ, _, _, x, M, T, e, f, Fm, q1, q2, q3, q4, q5, q6⟩ := stack _ J _ _ _ (extM_of_cfg J2 C N4)
  have D : ∀ y, At (p y) (m y) Z (fun j => φ j y) (fun j => c j y) (x y) (M y) T e f := fun y =>
    { J2 := J2, P := Fm.pol y, tab := Fm.tab y, PB := fun j => (C.fam j).pol y, tb := fun j => (C.fam j).tab y, tri := C.tri, one := C.one y, oc := C.oc y, inn := C.inn y, bal := C.bal y, ex := q1 y, on := q3, inj := q4, dj := q5
      sm := fun F hF => by
        rcases q6 F hF with h | ⟨j, -, h⟩
        · exact .inl (h y)
        · exact .inr ⟨j, h y⟩ }
  have hl : ∀ y j, ∃ t : ℝ, 0 < t ∧ M y (f j) = t • up 1 (-φ j y) := fun y j => ⟨a j y, C.a0 y j, q2 y j⟩
  refine ⟨W ⊕ (Σ j, U j), inferInstance, fun j v => .inr ⟨j, v⟩, fun j v => .inl (e j v), FaceTable (cZ Z T e f), fun y => Sum.elim (fun w => prj (x y w)) fun u => WithLp.toLp 2 (c u.1 y + r • (p y u.1 u.2 - c u.1 y)), ?_, fun y j v => ?_, fun y => ?_⟩
  · have tl : ∀ {g : S → EV 4}, (∀ k, Continuous fun y => g y k) → Continuous fun y => (WithLp.toLp 2 (g y) : E4) := fun h => (PiLp.continuous_toLp 2 _).comp (continuous_pi h)
    rintro (w | ⟨j, v⟩)
    · exact tl (g := fun y => Fin.tail (x y w)) fun k => Fm.xr w k.succ
    · refine tl fun k => ?_
      have h1 : Continuous fun y => c j y k := C.cc j k
      have h2 : Continuous fun y => p y j v k := (C.fam j).xr v k
      exact h1.add (continuous_const.mul (h2.sub h1))
  · show prj (x y (e j v)) = _; rw [q1, prj_up]
  · obtain ⟨δ, s⟩ := small_ex (D y) (hl y) r0 r1
    have G := collared (D y) (hl y) r0 r1 s
    have eu : (Sum.elim (fun w => prj (x y w)) fun u => WithLp.toLp 2 (c u.1 y + r • (p y u.1 u.2 - c u.1 y)) : W ⊕ (Σ j, U j) → E4) = fun i => prj (cX (p y) (fun j => c j y) (x y) r δ i) := by
      funext i; rcases i with w | u
      · rfl
      · exact (prj_up _ _).symm
    have mem : ∀ F, {i | cZ Z T e f F i} ∈ FaceTable (cZ Z T e f) := fun F => ⟨{F}, ⟨F, rfl⟩, by ext i; simp⟩
    have Nd : ∀ j v, fN P j y (fd p c P j y v) = p y j v - c j y := fun j v => by rw [← fd_eq C N4 j y v]; abel
    have fr : ∀ j A (B : Finset (U j)), (∀ v, v ∈ B ↔ Z j A v) → {i | cZ Z T e f (.inr (.inr ⟨j, A⟩)) i} = Frustum (fun v => (Sum.inr ⟨j, v⟩ : W ⊕ (Σ j, U j))) (fun v => .inl (e j v)) B := fun j A B hB => by
      ext i; constructor
      · rcases i with w | u
        · rintro ⟨v, rfl, h⟩; exact ⟨v, (hB v).2 h, .inr rfl⟩
        · rintro ⟨v, rfl, h⟩; exact ⟨v, (hB v).2 h, .inl rfl⟩
      · rintro ⟨v, h, rfl | rfl⟩
        · exact ⟨v, rfl, (hB v).1 h⟩
        · exact ⟨v, rfl, (hB v).1 h⟩
    have rg : ∀ j, {i | cZ Z T e f (.inr (.inl j)) i} = Set.range fun v => (Sum.inr ⟨j, v⟩ : W ⊕ (Σ j, U j)) := fun j => by
      ext i; constructor
      · rcases i with w | u
        · exact fun h => h.elim
        · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j z => ?_, fun j => ?_, ?_, fun j v => ?_, fun j v => ?_, fun j => ?_, ?_, ?_, ?_⟩
    · have := (D y).neP j
      exact (body_of ((D y).PB j) ((D y).tb j) (C.tri j) (on_face (D y) j) ((D y).tri_li j) (C.one y j) (C.oc y j) (C.inn y j) (fN_inj N4 j y) (fN_ker C N4 j y) (fd_eq C N4 j y)).smul r0
    · exact (WithLp.linearEquiv 2 ℝ (EV 4)).symm.injective.comp (fN_inj N4 j y)
    · show eg φ j y _ = 1; rw [eg_apply]; exact C.oc y j
    · show eg φ j y z = 0 ↔ _
      rw [eg_apply, fN_ker C N4 j y]
      exact exists_congr fun w => ⟨fun h => by rw [eN_apply, h], fun h => by rw [← h]; rfl⟩
    · have := (one_lt_inv₀ r0).2 r1; linarith
    · beta_reduce; rw [eu]; exact G.fan prj_ker prj_surj
    · show WithLp.toLp 2 (c j y + r • (p y j v - c j y)) = WithLp.toLp 2 (c j y) + eN P j y (r • fd p c P j y v)
      rw [eN_apply, map_smul, Nd]; rfl
    · show prj (x y (e j v)) = WithLp.toLp 2 (c j y) + eN P j y ((1 + (r⁻¹ - 1)) • r • fd p c P j y v)
      rw [add_sub_cancel, inv_smul_smul₀ r0.ne', eN_apply, q1, prj_up, ← WithLp.toLp_add, fd_eq C N4]
    · rw [← rg j]; exact mem _
    · rintro j B ⟨A, hA⟩; rw [← fr j A B hA]; exact mem _
    · rintro ⟨i, v | v⟩ ⟨j, w | w⟩ h
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj h)
        rw [eq_of_heq h]
      · exact absurd h (by simp [two])
      · exact absurd h (by simp [two])
      · have h : e i v = e j w := Sum.inl.inj h
        by_cases ij : i = j
        · subst ij; rw [q4 i h]
        · exact absurd ((q3 j _).2 ⟨w, h⟩) (q5 i j ij _ ((q3 i _).2 ⟨v, rfl⟩))
    · intro t ht sp
      beta_reduce at sp ⊢
      rw [eu] at sp ⊢
      obtain ⟨F, rfl⟩ := G.full prj_ker prj_surj ht sp
      rcases F with ⟨F, hF⟩ | j | ⟨j, A⟩
      · refine .inr (.inr (G.indep prj_ker (F := .inl ⟨F, hF⟩) ?_))
        have : Fintype {i | cZ Z T e f (.inl ⟨F, hF⟩) i} := Fintype.ofFinite _
        refine Fintype.linearIndependent_iff.2 fun b hb i => ?_
        have ex : ∀ i : W ⊕ (Σ j, U j), cZ Z T e f (.inl ⟨F, hF⟩) i → ∃ w, i = .inl w ∧ T F w := fun i hi => by
          rcases i with w | u
          exacts [⟨w, rfl, hi⟩, hi.elim]
        let b' : W → ℝ := fun w => if h : T F w then b ⟨.inl w, h⟩ else 0
        have s1 : ∑ w, b' w • x y w = 0 := by
          rw [← hb]
          refine (Finset.sum_bij_ne_zero (fun i _ _ => (ex i.1 i.2).choose) (fun _ _ _ => Finset.mem_univ _) (fun i _ _ i' _ _ h => ?_) (fun w _ hw => ?_) fun i _ _ => ?_).symm
          · exact Subtype.ext (by rw [(ex i.1 i.2).choose_spec.1, h, ← (ex i'.1 i'.2).choose_spec.1])
          · have hT : T F w := by by_contra q; exact hw (by simp only [b', dite_eq_right q, zero_smul])
            refine ⟨⟨.inl w, hT⟩, Finset.mem_univ _, ?_, ?_⟩
            · simp only [b', dite_eq_left hT] at hw; exact hw
            · exact (Sum.inl.inj (ex (.inl w) hT).choose_spec.1).symm
          · obtain ⟨h1, h2⟩ := (ex i.1 i.2).choose_spec
            simp only [b', dite_eq_left h2]
            have : i = ⟨.inl (ex i.1 i.2).choose, h2⟩ := Subtype.ext h1
            congr 1
            · exact congrArg b this
            · conv_lhs => rw [h1]
              rfl
        obtain ⟨w, h1, h2⟩ := ex i.1 i.2
        have := congrFun ((D y).ind hF (b := b') (fun w hw => by by_contra q; exact hw (dite_eq_right q)) s1) w
        simp only [b', dite_eq_left h2] at this
        exact (congrArg b (Subtype.ext h1)).trans this
      · exact .inl ⟨j, rg j⟩
      · have hB : ∀ v, v ∈ Finset.univ.filter (Z j A) ↔ Z j A v := fun v => by simp
        exact .inr (.inl ⟨j, _, ⟨A, hB⟩, fr j A _ hB⟩)

/-- **Section 10, the end of part (4), with no hypothesis about fans or cones.** Source: "The result is a straight family for F." A configuration in the chart `σ = 1` with a path of the frame maps (`Hom4`: the joint frame map is null-homotopic) has a straight family for the `F_j`.
Hand proof: `part_three` with r = 1/2 gives the fans with the collars; `growth_straight_of_system` with the inequalities (1.3) of the chart (`Cfg.lt`) gives the straight family. -/
theorem straight_of_cfg [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (N4 : Hom4 p φ c P y0) : PL.M6.Straight.Straight p := by
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let _ : ∀ j, LinearOrder (U j) := fun j => LinearOrder.lift' (Fintype.equivFin (U j)) (Equiv.injective _)
  obtain ⟨W, _, e, o, 𝒦, u, cu, -, H⟩ := part_three J2 C N4 (r := 1 / 2) (by norm_num) (by norm_num)
  have tl : ∀ {g : S → EV 4}, (∀ k, Continuous fun y => g y k) → Continuous fun y => (WithLp.toLp 2 (g y) : E4) := fun h => (PiLp.continuous_toLp 2 _).comp (continuous_pi h)
  have ed : ∀ j y v, WithLp.toLp 2 (c j y) + eN P j y (fd p c P j y v) = WithLp.toLp 2 (p y j v) := fun j y v => by rw [← fd_eq C N4 j y v]; rfl
  have k := growth_straight_of_system (T := fun j => Tri (Z j)) (c := fun j y => WithLp.toLp 2 (c j y)) (g := fun j y => eg φ j y) (d := fun j y => fd p c P j y) (N := fun j y => eN P j y) (h := fun j y => eh m Z c P j y) (ϱ := fun _ _ => (1 / 2 : ℝ)⁻¹ - 1)
    (ρ := 1 / 2) (by norm_num) (by norm_num) (fun j => tl (C.cc j)) (fun j => (innerSL ℝ).continuous.comp (tl (C.fc j))) (fun j v => by simp only [ed]; exact tl ((C.fam j).xr v)) (fun _ => continuous_const) cu
    (fun j y => by
      have := (H y).body j
      have := this.smul (ρ := (1 / 2 : ℝ)⁻¹) (by norm_num)
      simpa only [inv_smul_smul₀ (show (1 / 2 : ℝ) ≠ 0 by norm_num), smul_inv_smul₀ (show (1 / 2 : ℝ)⁻¹⁻¹ ≠ 0 by norm_num), inv_inv, smul_smul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_div, one_smul] using this)
    (fun y i j ij v => by rw [ed, eg_apply]; exact C.lt y i j ij v) H
  simp only [ed] at k
  exact k

end config

/-- **Section 10: the straight family, from a null-homotopic joint frame map.** A continuous family of systems of 3-polytopes over a compact Hausdorff space with a null-homotopic joint frame map has a configuration in the chart `σ = 1` whose bodies have only triangles as 2-faces and have a straight family; and each extension of the bodies gives an extension of the family.
Hand proof: the library theorem `start_of` gives the configuration, `straight_of_cfg` the straight family. -/
theorem straight_of_null {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] {J : Type} [Fintype J] (j0 : J) {V : J → Type} [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5) (J2 : 2 ≤ Fintype.card J)
    (cg : ∀ j v, CV (Cn S) fun y => g y j v) (fac : ∀ y j, Fac3 (L j) (g y j)) (N : NullFrMN j0 L g) :
    ∃ (U Φ : J → Type) (_ : ∀ j, Fintype (U j)) (_ : ∀ j, Fintype (Φ j)) (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4) (l : J → S → EV 5),
      Cfg p m Z φ a c ∧ PL.M6.Straight.Straight p ∧ (ExtM (Cn S) (lf φ a) (fun y j v => up 1 (p y j v)) → ExtM (Cn S) l g) := by
  obtain ⟨U, Φ, _, _, p, m, Z, φ, a, c, P, y0, l, C, N4, back⟩ := start_of PT4.JqT.triStep PT4.JqT.growOf S J j0 V L g J2 cg fac N
  exact ⟨U, Φ, _, _, p, m, Z, φ, a, c, l, C, straight_of_cfg J2 C N4, back⟩

end MarkedFacets.Remarks.Collar
