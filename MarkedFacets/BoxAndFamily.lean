/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.PartThree
public import MarkedFacets.CompactFamilies

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, the end of the proof of (∗), for the given system: the slab to the box, and the straight family for `F`

PRINTED (part (3)): "The body N_j⁻¹D_j has the constant frame 1. So by the proof of Theorem F there is a slab from 2D_j to N_jB. By Step (a) we may move its second end so that 0 is the centre of both ends."
PRINTED (end of part (4)): "The result is a straight family for F."

HAND PROOF
(a) `fam_hc`. The linear map z ↦ t z + (1 - t)(φ·z)c is invertible (put 1/t for t), it is the homothety with the centre c and the factor t on the hyperplane φ = 1. So c + t(F - c) is a family of polytopes with the table of F.
(b) `slab_to_box`. The columns of N_j are the edges b - a, c' - a, d - a at a corner of F_j. The edges at the corner of c_j + tD_j are t times these columns; the edges at a corner of the box c_j + N_jB are 2 times these columns. So the frame of the box is the frame of c_j + tD_j times the constant matrix (2/t)·1, and the library theorem `slab_frame` (the proof of Theorem F) gives the slab. For t = 2 this is the printed slab.
(c) `hom4_given`. The homotopy of Ω = (A_j), A_j = (c_j | N_j), to a constant is made into a path that starts and ends over y₀ or y (`dpath`). With (b) for t = 1 and all j this is the structure `Hom4` for the bodies F_j themselves.
(d) `straight_given`: (c) and `straight_of_cfg`.
(e) `straight_family_for_F`. For a system F in ℝ⁵ whose 2-faces are triangles, the chart of the paper (the basis M_{j0}(y) of ker σ, the origin p) has the bodies with the same names of vertices; the joint frame map is Ω in this chart. Then (d).

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `slab_to_box` STRONGER; `hom4_given`, `straight_given`, `straight_family_for_F` SAME.
-/

open Module Matrix Filter Topology

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq unitInterval

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section slab
variable {S : Type} [TopologicalSpace S]

/-- The homothetic copies `c + t (F - c)` of a family of bodies in the hyperplanes `φ = 1` are a family with the same table. A step.
Hand proof: (a) of the first comment. -/
theorem fam_hc {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV 4} {m : S → Φ → EV 4} {Z : Φ → V → Prop} (F : Fam (Cn S) x m Z) {h c : S → EV 4} (hh : CV (Cn S) h) (hc : CV (Cn S) c)
    (h1 : ∀ y v, h y ⬝ᵥ x y v = 1) (oc : ∀ y, h y ⬝ᵥ c y = 1) {t : ℝ} (t0 : 0 < t) : ∃ m' : S → Φ → EV 4, Fam (Cn S) (fun y v => c y + t • (x y v - c y)) m' Z := by
  have q := t0.ne'
  let G : S → ℝ → EV 4 → EV 4 := fun y t z => t • z + ((1 - t) * (h y ⬝ᵥ z)) • c y
  have Gh : ∀ y t z, h y ⬝ᵥ G y t z = h y ⬝ᵥ z := fun y t z => by
    simp only [G, dotProduct_add, dotProduct_smul, oc, smul_eq_mul]; ring
  have GG : ∀ y s t z, s * t = 1 → G y s (G y t z) = z := fun y s t z st => by
    have e := Gh y t z
    have : G y s (G y t z) = s • G y t z + ((1 - s) * (h y ⬝ᵥ z)) • c y := by rw [← e]
    rw [this]; funext i
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (z i - (h y ⬝ᵥ z) * c y i) * st
  let E : S → EV 4 ≃ₗ[ℝ] EV 4 := fun y =>
    { toFun := G y t, invFun := G y t⁻¹
      map_add' := fun a b => by funext i; simp only [G, dotProduct_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r a => by funext i; simp only [G, dotProduct_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun z => GG y _ _ z (inv_mul_cancel₀ q)
      right_inv := fun z => GG y _ _ z (mul_inv_cancel₀ q) }
  let B : S → EV 4 → EV 4 := fun y u => t⁻¹ • u + ((1 - t⁻¹) * (u ⬝ᵥ c y)) • h y
  have BE : ∀ y u z, B y u ⬝ᵥ E y z = u ⬝ᵥ z := fun y u z => by
    show (t⁻¹ • u + ((1 - t⁻¹) * (u ⬝ᵥ c y)) • h y) ⬝ᵥ (t • z + ((1 - t) * (h y ⬝ᵥ z)) • c y) = _
    simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, oc, smul_eq_mul]; field_simp; ring
  have ex : ∀ y v, c y + t • (x y v - c y) = E y (x y v) := fun y v => by
    show _ = t • x y v + ((1 - t) * (h y ⬝ᵥ x y v)) • c y
    rw [h1]; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨fun y f => B y (m y f), fun y => ?_, fun y f v => ?_, fun v => ?_, fun f => ?_⟩
  · have := PT4.Jl.pol_lin (F.pol y) (E y) (B y) (BE y)
    simpa only [ex] using this
  · rw [ex, BE]; exact F.tab y f v
  · exact hc.add (PT4.Jl.cont_cls _) (CV.smul (F := Cn S) (r := fun _ => t) (PT4.Jl.cont_cls _) continuous_const ((F.xr v).sub (PT4.Jl.cont_cls _) hc))
  · refine CV.add (F := Cn S) (PT4.Jl.cont_cls _) (CV.smul (F := Cn S) (r := fun _ => t⁻¹) (PT4.Jl.cont_cls _) continuous_const (F.lr f)) (CV.smul (F := Cn S) (PT4.Jl.cont_cls _) ?_ hh)
    exact continuous_const.mul (CV.dot (PT4.Jl.cont_cls _) (F.lr f) hc)

/-- **Section 10, part (3): the slab to the box.** Source: "So by the proof of Theorem F there is a slab from 2D_j to N_jB. … we may move its second end so that 0 is the centre of both ends."
Here `x y` are the vertices of the body `F_j` in the hyperplane `h = 1`, `c y` its inner point, `A y = (c | N)` with the frame `N` of a corner of the body; `c + t (x - c)` is `c_j + t D_j` and `bx (A y)` is the box `c_j + N_j B`, `B = [-1,1]³`. The printed slab is the case `t = 2`.
Hand proof: (b) of the first comment.
Fidelity: STRONGER than the sentence: each factor `t > 0`, and `S` is any space; no hypothesis about a homotopy is used, as in the print. The ends are written in the hyperplane of `F_j` with the centre `c_j`, and not in the coordinates of the directions; `Slab` is the relation of Step "slabs" of the paper, for the class of the continuous functions. -/
theorem slab_to_box {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV 4} {m : S → Φ → EV 4} {Z : Φ → V → Prop} (F : Fam (Cn S) x m Z) {h c : S → EV 4} (hh : CV (Cn S) h) (hc : CV (Cn S) c)
    (h1 : ∀ y v, h y ⬝ᵥ x y v = 1) (oc : ∀ y, h y ⬝ᵥ c y = 1) {a b c' d : V} {f f' : Φ} (C : Cor Z a b c' d f f') {A : S → M4} (Ar : ∀ i j, Continuous fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0)
    (c0 : ∀ y, c y = fun i => A y i 0) (e1 : ∀ y, x y b - x y a = fun i => A y i 1) (e2 : ∀ y, x y c' - x y a = fun i => A y i 2) (e3 : ∀ y, x y d - x y a = fun i => A y i 3) {t : ℝ} (t0 : 0 < t) :
    Slab (Cn S) h (fun y v => c y + t • (x y v - c y)) fun y => bx (A y) := by
  obtain ⟨m1, F1⟩ := fam_hc F hh hc h1 oc t0
  obtain ⟨m', F'⟩ := box_fam Ar A0
  have h1' : ∀ y v, h y ⬝ᵥ (c y + t • (x y v - c y)) = 1 := fun y v => by rw [dotProduct_add, dotProduct_smul, dotProduct_sub, h1, oc, sub_self, smul_zero, add_zero]
  have ck : ∀ y (k : Fin 3), h y ⬝ᵥ (fun i => A y i k.succ) = 0 := fun y k => by
    fin_cases k
    · show h y ⬝ᵥ (fun i => A y i 1) = 0; rw [← e1, dotProduct_sub, h1, h1, sub_self]
    · show h y ⬝ᵥ (fun i => A y i 2) = 0; rw [← e2, dotProduct_sub, h1, h1, sub_self]
    · show h y ⬝ᵥ (fun i => A y i 3) = 0; rw [← e3, dotProduct_sub, h1, h1, sub_self]
  have hb : ∀ y s, h y ⬝ᵥ bx (A y) s = 1 := fun y s => by
    rw [bx_col, dotProduct_add, dotProduct_sum, ← c0, oc]; simp only [dotProduct_smul, ck, smul_zero, Finset.sum_const_zero, add_zero]
  have hM : EProd (Cn S) fun _ : S => (diagonal fun _ => (2 / t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    have := (EProd.one (F := Cn S)).dia (fun _ _ => 2 / t) (fun _ => continuous_const) fun _ _ => by positivity
    simpa using this
  refine slab_frame (PT4.Jl.cont_cls _) hh F1 (fun y v => by rw [h1']; exact one_pos) F' (fun y s => by rw [hb]; exact one_pos) C box_cor hM ?_
  have dif : ∀ y v w, c y + t • (x y v - c y) - (c y + t • (x y w - c y)) = t • (x y v - x y w) := fun y v w => by
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  funext y k
  rw [bm_di]
  simp only [cfr, nrm_one (h1' y _), nrm_one (hb y _), dif]
  rw [e1, e2, e3]
  have q := t0.ne'
  fin_cases k <;> (funext i; simp [bx_col, Fin.sum_univ_three, s1]; field_simp; ring)

end slab

section given
variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}

/-- The matrices `A_j = (c_j | N_j)` of Section 10: the first column is the centre `c_j`, the columns of `N_j` are the edges at one corner of the body `F_j` (the frame of `F_j`). The corners are the same for all `y`. -/
structure ChartFrame (p : S → ∀ j, U j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (c : J → S → EV 4) (v0 v1 v2 v3 : ∀ j, U j) (A : J → S → M4) : Prop where
  cor : ∀ j, ∃ f f', Cor (Z j) (v0 j) (v1 j) (v2 j) (v3 j) f f'
  c0 : ∀ j y, c j y = fun i => A j y i 0
  e1 : ∀ j y, p y j (v1 j) - p y j (v0 j) = fun i => A j y i 1
  e2 : ∀ j y, p y j (v2 j) - p y j (v0 j) = fun i => A j y i 2
  e3 : ∀ j y, p y j (v3 j) - p y j (v0 j) = fun i => A j y i 3

/-- `Ω = (A_j)` is homotopic to one constant: there are paths of invertible matrices from a constant list to `A_j(y)`, such that the first columns have pairwise different directions. -/
def ChartNull (A : J → S → M4) : Prop :=
  ∃ (K : J → M4) (H : J → I × S → M4), (∀ j a b, Continuous fun x => H j x a b) ∧ (∀ j x, (H j x).det ≠ 0) ∧ (∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => H i x a 0) ≠ t • fun a => H j x a 0) ∧ (∀ j y, H j (0, y) = K j) ∧ ∀ j y, H j (1, y) = A j y

/-- **Section 10, part (3): the paths and the slabs for the given bodies `F_j`.** Source: "The body N_j⁻¹D_j has the constant frame 1. So by the proof of Theorem F there is a slab from 2D_j to N_jB."
A configuration (the normal form of the paper) whose matrices `A_j = (c_j | N_j)` are homotopic to one constant has the structure `Hom4`, which `part_three` and `straight_of_cfg` have as a hypothesis, for these bodies themselves; and for each `j` there is a slab from `2D_j` to `N_jB`, both with the centre `c_j`.
Hand proof: (b) and (c) of the first comment.
Fidelity: the hypotheses are the normal form and the homotopy of `Ω`, as printed. The space `S` is any space with a point `y0`. No hypothesis about slabs. -/
theorem hom4_given (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {A : J → S → M4} (R : ChartFrame p Z c v0 v1 v2 v3 A) (N : ChartNull A) (y0 : S) :
    (∃ P : J → I × S → M4, Hom4 p φ c P y0 ∧ ∀ j y, P j (1, y) = A j y) ∧ ∀ j, Slab (Cn S) (φ j) (fun y v => c j y + (2 : ℝ) • (p y j v - c j y)) fun y => bx (A j y) := by
  obtain ⟨K, H, Hc, Hd, Hr, H0, H1⟩ := N
  have Ac : ∀ j i k, Continuous fun y => A j y i k := fun j i k => by
    have := (Hc j i k).comp (Continuous.prodMk (continuous_const (y := (1 : I))) (continuous_id (X := S)))
    refine this.congr fun y => ?_; show H j (1, y) i k = _; rw [H1]
  have A0 : ∀ j y, (A j y).det ≠ 0 := fun j y => H1 j y ▸ Hd j (1, y)
  have sl : ∀ j (t : ℝ), 0 < t → Slab (Cn S) (φ j) (fun y v => c j y + t • (p y j v - c j y)) fun y => bx (A j y) := fun j t t0 => by
    obtain ⟨f, f', cor⟩ := R.cor j
    exact slab_to_box (C.fam j) (C.fc j) (C.cc j) (fun y v => C.one y j v) (fun y => C.oc y j) cor (Ac j) (A0 j) (R.c0 j) (R.e1 j) (R.e2 j) (R.e3 j) t0
  refine ⟨?_, fun j => sl j 2 two_pos⟩
  let PP : J → I × S → M4 := fun j x => H j (Set.projIcc (0 : ℝ) 1 zero_le_one |2 * (x.1 : ℝ) - 1|, if (x.1 : ℝ) ≤ 1 / 2 then y0 else x.2)
  have P1 : ∀ j y, PP j (1, y) = A j y := fun j y => by
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one |2 * ((1 : I) : ℝ) - 1| = 1 := by norm_num
    show H j (_, if ((1 : I) : ℝ) ≤ 1 / 2 then y0 else y) = _
    rw [h1, ite_eq_right (by norm_num), H1]
  have P0 : ∀ j y, PP j (0, y) = A j y0 := fun j y => by
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one |2 * ((0 : I) : ℝ) - 1| = 1 := by norm_num
    show H j (_, if ((0 : I) : ℝ) ≤ 1 / 2 then y0 else y) = _
    rw [h1, ite_eq_left (by norm_num), H1]
  refine ⟨PP, ⟨fun j i n => dpath (κ := K j i n) (Hc j i n) (fun y => by rw [H0]) y0, fun j x => Hd j _, fun x i j ij t t0 => Hr _ i j ij t t0, fun j y => by rw [P0, P1], fun j y i => ?_, fun j y n => ?_, fun j => ?_⟩, P1⟩
  · rw [P1]; exact (congrFun (R.c0 j y) i).symm
  · simp only [P1]
    fin_cases n
    · show φ j y ⬝ᵥ (fun i => A j y i 1) = 0; rw [← R.e1, dotProduct_sub, C.one, C.one, sub_self]
    · show φ j y ⬝ᵥ (fun i => A j y i 2) = 0; rw [← R.e2, dotProduct_sub, C.one, C.one, sub_self]
    · show φ j y ⬝ᵥ (fun i => A j y i 3) = 0; rw [← R.e3, dotProduct_sub, C.one, C.one, sub_self]
  · simp only [P1]
    simpa using sl j 1 one_pos

/-- **Section 10, the end of the proof of (∗), in the normal form.** Source: "The result is a straight family for F."
Let the bodies `F_j` over a compact space be in the normal form of the paper (the chart `σ = 1`, triangles as 2-faces) and let `Ω = (A_j)`, `A_j = (c_j | N_j)`, be homotopic to one constant. Then there is a straight family for the `F_j` themselves.
Hand proof: (d) of the first comment.
Fidelity: no slab is a hypothesis, and the straight family is for the given bodies. `S` is Hausdorff and not empty. The route from the slab to the fans is the one of `part_three`, not the printed one. -/
theorem straight_given [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {A : J → S → M4} (R : ChartFrame p Z c v0 v1 v2 v3 A) (N : ChartNull A) :
    PL.M6.Straight.Straight p := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  obtain ⟨⟨P, N4, -⟩, -⟩ := hom4_given C R N y0
  have : Nonempty S := ⟨y0⟩
  exact straight_of_cfg J2 C N4

end given

section system
open MarkedFacets.Challenge MarkedFacets.Solution
variable {S J : Type} [TopologicalSpace S] {V : J → Type} [Fintype J] [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {F : S → ∀ j, V j → Fin 5 → ℝ}

/-- **Section 10, the end of the proof of (∗): "The result is a straight family for F."** Let `S` be compact and let `F` be a continuous family of systems of `m ≥ 2` facets over `S`, with fixed face lists, whose joint frame map is homotopic to one constant, and let all 2-faces of the `F_j` be triangles (Step "triangles" reduces (∗) to this case). Then in the chart of the paper there is a straight family for `F` itself: the bodies `p` of the chart have the vertices of `F` with the same names. The chart is one linear change `B y` of `ℝ⁵`, continuous in `y`, that takes `(1, p_jv)` to a positive multiple of `F_jv`; `p` is a configuration in the normal form, and `c_j` is the mean of the vertices.
Hand proof: (e) of the first comment.
Fidelity: the words for systems, joint frame map and homotopy are those of `Challenge.lean`, as in `MarkedFacets.Remarks.star`. `S` is any compact Hausdorff space that is not empty. The triangles are a hypothesis: the print has them from Step "triangles", and without them no straight family exists, because a cone next to a 2-face with four vertices is not simplicial. The statement is about the family of the print, not about a new system. The route is not the printed one (see `part_three`). -/
theorem straight_family_for_F [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (cF : Continuous F) (hF : ∀ y, IsSystem L (F y))
    (tri : ∀ j, ∀ Z ∈ L j, Z ≠ Set.univ → (∀ Z' ∈ L j, Z' ≠ Set.univ → Z ⊆ Z' → Z' = Z) → Z.ncard = 3) (j0 : J) {A : J → S → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : IsJointFrameMap (ContinuousFunctions S) L F j0 A) (h : HomotopicToOneConstant j0 (ContinuousFunctions (unitInterval × S)) A) :
    ∃ (p : S → ∀ j, V j → EV 4) (B : S → Matrix (Fin 5) (Fin 5) ℝ) (k : S → ∀ j, V j → ℝ), (∀ i n, Continuous fun y => B y i n) ∧ (∀ y, (B y).det ≠ 0) ∧ (∀ j v, Continuous fun y => k y j v) ∧
      (∀ y j v, 0 < k y j v ∧ up 1 (p y j v) ᵥ* B y = k y j v • F y j v) ∧
      (∃ (Φ : J → Type) (_ : ∀ j, Fintype (Φ j)) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → V j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ), Cfg p m Z φ a fun j y => (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, p y j v) ∧
      PL.M6.Straight.Straight p := by
  obtain ⟨l, v0, v1, v2, v3, hc, Ae⟩ := hA
  obtain ⟨lc, P, h3⟩ := choice_iff.1 hc
  choose f f' C using h3
  obtain ⟨K, H, Hc, Hd, -, Hr, H0, H1⟩ := h
  have gc : ∀ j v, CV (Cn S) fun y => F y j v := fun j v i => (continuous_apply i).comp ((continuous_apply v).comp ((continuous_apply j).comp cF))
  have fac : ∀ y j, Fac3 (L j) (F y j) := fun y j => threePolytope_iff.1 ((hF y).1 j)
  have nV : ∀ j, Nonempty (V j) := fun j => ⟨v0 j⟩
  let _ : ∀ j, Fintype (Ft (L j)) := fun j => Fintype.ofFinite _
  have hB : ∀ y, (Bm (pM (fun j => l j y) (F y)) (mM (fun j => l j y) (F y) v0 v1 v2 v3 j0)).det ≠ 0 := fun y => Bm_det (sg_pM (P y) J2) (sg_mM (P y) J2 j0) (mM_li (P y) J2 (fac y) j0 (C j0))
  choose m Fm using fun j => chart_fam J2 P lc gc hB fac j
  have cl : ∀ y j, _ := fun y j => col (hB y) (Ae y j)
  have mi : ∀ y j f, 0 < m j y f ⬝ᵥ cq (fun j => l j y) (F y) v0 v1 v2 v3 j0 j := fun y j f => by
    rw [cq_mean, dotProduct_smul, dotProduct_sum]
    refine mul_pos (by have := Fintype.card_pos (α := V j); positivity) ?_
    obtain ⟨v, hv⟩ := ((Fm j).pol y).nz f
    exact Finset.sum_pos' (fun v _ => ((Fm j).pol y).nn f v) ⟨v, Finset.mem_univ _, hv⟩
  have cfg : Cfg (fun y j v => Dq (fun j => l j y) (F y) v0 v1 v2 v3 j0 j v) (fun y j f => m j y f) (fun j (f : Ft (L j)) v => v ∈ f.1) (fun j y => fq (fun j => l j y) (F y) v0 v1 v2 v3 j0 j) (fun j y => aq (fun j => l j y) (F y) j)
      fun j y => cq (fun j => l j y) (F y) v0 v1 v2 v3 j0 j :=
    ⟨Fm, fun j f => tri j f.1 f.2.1 f.2.2.1 f.2.2.2, cs_f J2 P lc gc, cs_a J2 P lc gc, cs_c J2 P lc gc hB, fun y => q_one (P y) J2 (hB y), fun y => q_lt (P y) J2 (hB y), fun y j => a_pos (P y) J2 j,
      fun y => q_az (P y) J2, fun y => q_a1 (P y) J2, fun y => q_oc (P y) J2 (hB y), mi, fun y => q_bal J2 (hB y)⟩
  have e : (fun j y => cq (fun j => l j y) (F y) v0 v1 v2 v3 j0 j) = fun j y => (Fintype.card (V j) : ℝ)⁻¹ • ∑ v, Dq (fun j => l j y) (F y) v0 v1 v2 v3 j0 j v := by funext j y; exact cq_mean j
  have cfg' := cfg
  rw [e] at cfg'
  refine ⟨_, fun y => Bm (pM (fun j => l j y) (F y)) (mM (fun j => l j y) (F y) v0 v1 v2 v3 j0), fun y j v => ((sgm fun j => l j y) ⬝ᵥ F y j v)⁻¹, cs_Bm J2 P lc gc, hB, fun j v => ?_, fun y j v => ⟨inv_pos.2 (sg0 (P y) J2 j v), co_nr (P y) J2 (hB y) j v⟩,
    ⟨fun j => Ft (L j), inferInstance, _, _, _, _, cfg'⟩, straight_given J2 cfg (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (A := A) ⟨fun j => ⟨f j, f' j, C j⟩, fun j y => (cl y j).1, fun j y => (cl y j).2.1, fun j y => (cl y j).2.2.1, fun j y => (cl y j).2.2.2⟩ ⟨K, H, Hc, Hd, Hr, H0, H1⟩⟩
  exact (PT4.Jl.cont_cls _).inv _ (CV.dot (PT4.Jl.cont_cls _) (cs_sg lc) (gc j v)) fun y => (sg0 (P y) J2 j v).ne'

end system

end MarkedFacets.Remarks.Collar

/-!
# Section 10, part (3) of the proof of (∗): the filling of the boxes, and the replacement in the fans of (2)

PRINTED: "The projection of this slab divides the enlarged box, outside the first end of the slab, into cells. … The frustum from D_j to 2D_j projects to a homothetic collar of D_j, with one frustum over each triangle of the boundary. … Divide all other cells into simplices without new vertices, by an order of the names that begins with the order in (2) on the vertices of B. Scale everything by r/s. This fills the box B_j(y) with the cell F'_j = c_j + r'D_j, r' = r/s, with its collar, and with simplices. The division of the boundary of B is the one that we take in (2), so this filling can replace the cones inside B_j(y) in the fans of (2). The resulting fans satisfy the conditions of a straight family for the systems (F'_1, …, F'_m), except that the frusta of the collars still have to be divided into simplices."

HAND PROOF
(f) The projection (`shl_of`, `Shl`). Let l_f be the facet forms of the slab from 2D_j to N_jB (`slab_to_box`, t = 2), f0 its first end and f1 its second end. To multiply the second end by s and to project along (1, 0) is the same as to project the slab along o = (s, (s - 1)c). The forms l_f, f ≠ f1, are positive at o for large s: l_f(o) = l_f(1, 0) + (s - 1) l_f(1, c), and l_f(1, c) > 0 because (1, c) is the centre of the second end (`box_pos`); S is compact (`bigK`). And l_{f1}(o) = -1.
(g) The cells (`Shl.cells`). For two facets f, f' ≠ f1 the form l_{f'}/l_{f'}(o) - l_f/l_f(o) is 0 at o, so it is a form on ℝ⁴; it is ≥ 0 on the cell of f and ≤ 0 on the cell of f', and it is 0 exactly on the common vertices. So two cells meet in a common face. The body K = D_j and the frusta between K and 2K over its triangles are compared by the forms g, h_B of the hyperplane and of the triangles, and with the cell of a facet f by the form of f0 and f: it is positive on K, because l_f > 0 at (0, c). They fill the first end (`Shl.collar`), and all cells fill the box (`Shl.fromBox`): over a point of the box go down along o until the first form l_f, f ≠ f1, is 0. This is the graph of the function t of the print.
(h) The division (`pull_cx`, `Shl.fill_cx`). The cells other than K and the frusta are divided by an order of the names (`pulling_cones`). A common face of a frustum and another cell is a part of a triangle, so it is simplicial and it is not divided. Thus the simplices, K, the frusta and their faces are a list of cones that meet in common faces. The table of this list is the same for all y (`Shl.table`): the faces of the cell of f are the sets of vertices on f and on some more facets, the faces of K are K and the parts of its triangles, and the faces of a frustum are the frusta, the inner and the outer triangles over the parts of its triangle.
(i) The boundary (`Shl.ridge`). A 2-face of the box is in exactly one more facet f of the slab: its form is a combination of the forms of the slab with coefficients ≥ 0. The order of the names begins with the order of the vertices of B (`ord_ext`), so the pulling of this face in the cell of f gives the chosen triangles (`pull_map`).
(j) The replacement is `replace_cx`. The cones over the chosen triangles from the centre fill the cone over the box (`box_star`: go from a point of the box away from the centre to the first 2-face).
(k) The new list of cones covers ℝ⁴, so it is a complete fan (`Cx.fan`). A cone of full dimension is not a proper face, so it is an old simplicial cone, a cone over F'_j or over a frustum, or a simplex of a filling. These are the conditions of `CollarFan`.

The lemmas without a printed sentence are steps of this proof.

FIDELITY. See `box_filling`, `new_fans` and `straight_of_boxes`. Clean: only the three standard axioms, no cited theorem. Dimension 4, as in Section 10.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `box_filling` SAME. `new_fans` and `straight_of_boxes` SAME, but with the fans of part (2) as a hypothesis (`BoxFans`); `Joined.lean` proves that fans with all these properties exist (`fans_exist`).
`replace_cx` WEAKER: it says that the new cones are pointed cones that meet in common faces, and not that they cover the space; `replace_fan` in `Joined.lean` has that.
-/

namespace MarkedFacets.Remarks.Collar

open scoped Classical
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp PT4.Jq
open PL.M6.Secant (cone)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### Lists of cones -/

section lists

variable {N : Type} [Fintype N] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : N → E}

/-- `G` is the set of the generators of a face of the cone over `F`. -/
def SF (P : N → E) (F G : Set N) : Prop := G ⊆ F ∧ ∃ l : E →ₗ[ℝ] ℝ, ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)

theorem SF.sub_cell {F F' G : Set N} (h : SF P F G) (s : F' ⊆ F) : SF P F' (F' ∩ G) := by
  obtain ⟨-, l, hl⟩ := h
  exact ⟨Set.inter_subset_left, l, fun v hv => ⟨(hl v (s hv)).1, (hl v (s hv)).2.trans ⟨fun k => ⟨hv, k⟩, fun k => k.2⟩⟩⟩

theorem SF.trans {F G H : Set N} (h : SF P F G) (h' : SF P G H) : SF P F H := by
  obtain ⟨s, l, hl⟩ := h
  obtain ⟨s', l', hl'⟩ := h'
  have t0 : ∀ v, 0 ≤ |l' (P v)| / |l (P v)| := fun v => div_nonneg (abs_nonneg _) (abs_nonneg _)
  set t : ℝ := ∑ v, |l' (P v)| / |l (P v)| + 1 with ht
  have t1 : 0 < t := by have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => t0 v; linarith
  refine ⟨s'.trans s, t • l + l', fun v hv => ?_⟩
  have e : (t • l + l') (P v) = t * l (P v) + l' (P v) := rfl
  rw [e]
  by_cases vG : v ∈ G
  · rw [(hl v hv).2.2 vG, mul_zero, zero_add]; exact hl' v vG
  · have p : 0 < l (P v) := lt_of_le_of_ne (hl v hv).1 fun k => vG ((hl v hv).2.1 k.symm)
    have q : |l' (P v)| < t * l (P v) := by
      rw [← div_lt_iff₀ p]
      have : |l' (P v)| / |l (P v)| ≤ ∑ v, |l' (P v)| / |l (P v)| := Finset.single_le_sum (f := fun v => |l' (P v)| / |l (P v)|) (fun v _ => t0 v) (Finset.mem_univ v)
      rw [abs_of_pos p] at this; linarith
    have q' := neg_abs_le (l' (P v))
    exact ⟨by linarith, fun k => absurd k (by linarith), fun k => absurd (s' k) vG⟩

theorem cone_le {s t : Set N} (h : s ⊆ t) {x : E} (hx : x ∈ cone P s) : x ∈ cone P t := by
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx; exact mem_cone_of w0 fun i hi => h (w1 i hi)

theorem cone_nn {F : Set N} {l : E →ₗ[ℝ] ℝ} (h : ∀ v ∈ F, 0 ≤ l (P v)) {x : E} (hx : x ∈ cone P F) : 0 ≤ l x := by
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
  rw [form_cone]; exact Finset.sum_nonneg fun i _ => by
    by_cases q : w i = 0
    · rw [q, zero_mul]
    · exact mul_nonneg (w0 i) (h i (w1 i (mem_supp.2 q)))

theorem in_sf {F G : Set N} {l : E →ₗ[ℝ] ℝ} (hl : ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)) {x : E} (hx : x ∈ cone P F) (z : l x = 0) : x ∈ cone P (F ∩ G) := by
  have : x ∈ {x ∈ cone P F | l x = 0} := ⟨hx, z⟩
  rw [face_cone fun i hi => (hl i hi).1] at this
  refine cone_le ?_ this
  exact fun i hi => ⟨hi.1, (hl i hi.1).2.1 hi.2⟩

theorem sf_zero {F G : Set N} {l : E →ₗ[ℝ] ℝ} (hl : ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)) {x : E} (s : G ⊆ F) (hx : x ∈ cone P G) : l x = 0 := by
  refine le_antisymm ?_ (cone_nn (fun v hv => (hl v (s hv)).1) hx)
  have := cone_nn (l := -l) (fun v hv => by rw [LinearMap.neg_apply, (hl v (s hv)).2.2 hv, neg_zero]) hx
  rw [LinearMap.neg_apply] at this; linarith

/-- One form that is `≥ 0` on the first cone and `≤ 0` on the second one gives the common face. -/
theorem meet_of {F G : Set N} (l : E →ₗ[ℝ] ℝ) (h1 : ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)) (h2 : ∀ v ∈ G, l (P v) ≤ 0 ∧ (l (P v) = 0 ↔ v ∈ F)) :
    SF P F (F ∩ G) ∧ SF P G (G ∩ F) ∧ ∀ x, x ∈ cone P F → x ∈ cone P G → x ∈ cone P (F ∩ G) := by
  refine ⟨⟨Set.inter_subset_left, l, fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.trans ⟨fun k => ⟨hv, k⟩, fun k => k.2⟩⟩⟩, ⟨Set.inter_subset_left, -l, fun v hv => ⟨?_, ?_⟩⟩, fun x a b => in_sf h1 a (le_antisymm ?_ (cone_nn (fun v hv => (h1 v hv).1) a))⟩
  · rw [LinearMap.neg_apply]; linarith [(h2 v hv).1]
  · rw [LinearMap.neg_apply, neg_eq_zero]; exact (h2 v hv).2.trans ⟨fun k => ⟨hv, k⟩, fun k => k.2⟩
  · have := cone_nn (l := -l) (fun v hv => by rw [LinearMap.neg_apply]; linarith [(h2 v hv).1]) b
    rw [LinearMap.neg_apply] at this; linarith

theorem ind_in {F G A : Set N} {l : E →ₗ[ℝ] ℝ} (hl : ∀ v ∈ F, 0 ≤ l (P v) ∧ (l (P v) = 0 ↔ v ∈ G)) (sA : A ⊆ F) (z : l (∑ i, (if i ∈ A then (1 : ℝ) else 0) • P i) = 0) : A ⊆ G := fun i hi => by
  rw [form_cone] at z
  have nn : ∀ k ∈ Finset.univ, 0 ≤ (if k ∈ A then (1 : ℝ) else 0) * l (P k) := fun k _ => by
    split_ifs with q
    · rw [one_mul]; exact (hl k (sA q)).1
    · rw [zero_mul]
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 z i (Finset.mem_univ i)
  rw [ite_eq_left hi, one_mul] at this; exact (hl i (sA hi)).2.1 this

theorem ind_cone {A F : Set N} (sA : A ⊆ F) : ∑ i, (if i ∈ A then (1 : ℝ) else 0) • P i ∈ cone P F :=
  mem_cone_of (fun i => by split_ifs <;> norm_num) fun i hi => sA (by by_contra q; exact mem_supp.1 hi (ite_eq_right q))

/-- **A list of cones**, given by the names of their generators: pointed cones with all their faces, each generator is a ray, and two cones meet in a common face. For a finite set of names this is a fan that does not have to be complete. -/
structure Cx (P : N → E) (K : Set (Set N)) : Prop where
  pointed : ∀ F ∈ K, SF P F ∅
  face : ∀ F ∈ K, ∀ G, SF P F G → G ∈ K
  ray : ∀ F ∈ K, ∀ v ∈ F, {v} ∈ K
  meet : ∀ F ∈ K, ∀ G ∈ K, SF P F (F ∩ G) ∧ ∀ x, x ∈ cone P F → x ∈ cone P G → x ∈ cone P (F ∩ G)

/-- A list of cones that covers the space is a complete fan. -/
theorem Cx.fan {K : Set (Set N)} (H : Cx P K) (cov : ∀ x, ∃ s ∈ K, x ∈ cone P s) : PL.M6.Secant.IsFan P K := by
  have pf : ∀ s ∈ K, ∀ s' ∈ K, s' ⊆ s → ∃ φ : E →ₗ[ℝ] ℝ, (∀ x ∈ cone P s, 0 ≤ φ x) ∧ cone P s' = {x ∈ cone P s | φ x = 0} := fun s hs s' hs' sub => by
    obtain ⟨⟨-, l, hl⟩, -⟩ := H.meet s hs s' hs'
    refine ⟨l, fun x hx => cone_nn (fun v hv => (hl v hv).1) hx, ?_⟩
    rw [face_cone fun i hi => (hl i hi).1]
    congr 1; ext i; exact ⟨fun h => ⟨sub h, (hl i (sub h)).2.2 ⟨sub h, h⟩⟩, fun h => ((hl i h.1).2.1 h.2).2⟩
  have ne : ∀ w, {w} ∈ K → P w ≠ 0 := fun w hw z => by
    obtain ⟨-, l, hl⟩ := H.pointed _ hw
    exact (hl w rfl).2.1 (by rw [z, map_zero])
  have inter : ∀ s ∈ K, ∀ s' ∈ K, s ∩ s' ∈ K ∧ cone P s ∩ cone P s' = cone P (s ∩ s') := fun s hs s' hs' =>
    ⟨H.face s hs _ (H.meet s hs s' hs').1, Set.Subset.antisymm (fun x hx => (H.meet s hs s' hs').2 x hx.1 hx.2) fun x hx => ⟨cone_le Set.inter_subset_left hx, cone_le Set.inter_subset_right hx⟩⟩
  refine ⟨fun s hs x hx hx' => ?_, H.ray, ne, fun s hs F => ⟨?_, ?_⟩, inter, cov, fun s hs => full_dim H.ray ne pf inter cov hs⟩
  · obtain ⟨-, l, hl⟩ := H.pointed s hs
    have a := cone_nn (fun v hv => (hl v hv).1) hx
    have b := cone_nn (fun v hv => (hl v hv).1) hx'
    rw [map_neg] at b
    exact cone_empty (v := P) (by have := in_sf hl hx (by linarith); rwa [Set.inter_empty] at this)
  · rintro ⟨φ, p1, rfl⟩
    have p0 : ∀ i ∈ s, 0 ≤ φ (P i) := fun i hi => p1 _ (gen_cone hi)
    rw [face_cone p0]
    exact ⟨{i ∈ s | φ (P i) = 0}, H.face s hs _ ⟨fun i hi => hi.1, φ, fun v hv => ⟨p0 v hv, fun k => ⟨hv, k⟩, fun k => k.2⟩⟩, fun i hi => hi.1, rfl⟩
  · rintro ⟨s', hs', sub, rfl⟩
    exact pf s hs s' hs' sub

theorem fan_gen {K : Set (Set N)} (H : PL.M6.Secant.IsFan P K) {s t : Set N} (hs : s ∈ K) (ht : t ∈ K) {i : N} (hi : i ∈ s) (h1 : P i ∈ cone P t) : i ∈ t := by
  by_contra q
  have k : P i ∈ cone P ({i} : Set N) ∩ cone P t := ⟨gen_cone rfl, h1⟩
  rw [(H.inter _ (H.ray s hs i hi) t ht).2, Set.singleton_inter_eq_empty.2 q] at k
  exact H.ne i (H.ray s hs i hi) (cone_empty k)

theorem fan_sf {K : Set (Set N)} (H : PL.M6.Secant.IsFan P K) {s t : Set N} (hs : s ∈ K) (ht : t ∈ K) (sub : t ⊆ s) : SF P s t := by
  obtain ⟨φ, p1, p2⟩ := (H.faces s hs _).2 ⟨t, ht, sub, rfl⟩
  refine ⟨sub, φ, fun v hv => ⟨p1 _ (gen_cone hv), fun k => ?_, fun k => ?_⟩⟩
  · exact fan_gen H hs ht hv (by rw [p2]; exact ⟨gen_cone hv, k⟩)
  · have : P v ∈ cone P t := gen_cone k
    rw [p2] at this; exact this.2

/-- The cones of a complete fan are a list of cones. -/
theorem cx_of_fan {K : Set (Set N)} (H : PL.M6.Secant.IsFan P K) : Cx P K := by
  have e0 : ∅ ∈ K := by
    obtain ⟨s, hs, -⟩ := H.cover 0
    rcases s.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact hs
    obtain ⟨t, ht, h⟩ := H.cover (-P w)
    have hw' := H.ray s hs w hw
    have q : w ∉ t := fun k => H.ne w hw' (H.pt t ht _ (gen_cone k) h)
    have := (H.inter _ hw' t ht).1
    rwa [Set.singleton_inter_eq_empty.2 q] at this
  refine ⟨fun s hs => fan_sf H hs e0 (Set.empty_subset _), fun s hs G ⟨sub, l, hl⟩ => ?_, H.ray, fun s hs t ht => ⟨fan_sf H hs (H.inter s hs t ht).1 Set.inter_subset_left, fun x a b => by rw [← (H.inter s hs t ht).2]; exact ⟨a, b⟩⟩⟩
  obtain ⟨s', hs', sub', e⟩ := (H.faces s hs {x ∈ cone P s | l x = 0}).1 ⟨l, fun x hx => cone_nn (fun v hv => (hl v hv).1) hx, rfl⟩
  have : G = s' := by
    ext v; constructor
    · intro hv
      refine fan_gen H hs hs' (sub hv) ?_
      rw [← e]; exact ⟨gen_cone (sub hv), (hl v (sub hv)).2.2 hv⟩
    · intro hv
      have : P v ∈ cone P s' := gen_cone hv
      rw [← e] at this; exact (hl v (sub' hv)).2.1 this.2
  rw [this]; exact hs'

/-- **The replacement of the cones around some rays.** Source: "so this filling can replace the cones inside B_j(y) in the fans of (2)."
`K0` is a list of cones, `z j` are rays of it (the centres of the boxes), `Q j` lists of cones (the fillings). Let each cone of `Q j` lie in the union of the cones of `K0` with the ray `z j` (`sub`); let the faces of these cones that do not contain `z j` be cones of `Q j` (`link`: the division of the boundary is the same); and let the fillings for two different `j` meet in 0 only (`ap`). Then the cones of `K0` without a ray `z j`, together with the fillings, are a list of cones.
Hand proof: let t be an old cone without z_j and s a cone of Q_j, and let x be in both. By `sub` x is in an old cone t' with the ray z_j, so x is in the common face t ∩ t', which is a cone of Q_j by `link`. In Q_j the cones t ∩ t' and s meet in a common face, so x is in the cone over t ∩ s. For the sum x of the generators in t ∩ s the form of the face t ∩ t' of t is 0, so t ∩ s ⊆ t'. Thus t ∩ s is a face of the face t ∩ t' of t, and a face of s. Two fillings meet in 0 by `ap`; the other pairs are clear.
Fidelity: the general form of the printed replacement, for each list of cones, each dimension and each finite list of rays z_j; "the division of the boundary is the one that we take in (2)" is `link`. WEAKER than the sentence in one word: that the new cones cover the space, if the old ones do, is not stated here; `replace_fan` in `Joined.lean` has it, and in `new_fans` the new list is a complete fan. -/
theorem replace_cx {J : Type} {K0 : Set (Set N)} {z : J → N} {Q : J → Set (Set N)} (H0 : Cx P K0) (HQ : ∀ j, Cx P (Q j)) (sub : ∀ j, ∀ s ∈ Q j, ∀ x ∈ cone P s, ∃ t ∈ K0, z j ∈ t ∧ x ∈ cone P t)
    (link : ∀ j, ∀ t ∈ K0, z j ∉ t → ∀ t' ∈ K0, z j ∈ t' → t ∩ t' ∈ Q j) (ap : ∀ i j, i ≠ j → ∀ s ∈ Q i, ∀ s' ∈ Q j, s ∩ s' = ∅ ∧ ∀ x, x ∈ cone P s → x ∈ cone P s' → x = 0) :
    Cx P ({t ∈ K0 | ∀ j, z j ∉ t} ∪ {s | ∃ j, s ∈ Q j}) := by
  have k1 : ∀ t ∈ K0, (∀ j, z j ∉ t) → ∀ j, ∀ s ∈ Q j, ∀ x, x ∈ cone P t → x ∈ cone P s → x ∈ cone P (t ∩ s) := fun t ht nz j s hs x a b => by
    obtain ⟨t', ht', hz, c⟩ := sub j s hs x b
    have := ((HQ j).meet _ (link j t ht (nz j) t' ht' hz) s hs).2 x ((H0.meet t ht t' ht').2 x a c) b
    refine cone_le ?_ this
    exact fun i hi => ⟨hi.1.1, hi.2⟩
  have k2 : ∀ t ∈ K0, (∀ j, z j ∉ t) → ∀ j, ∀ s ∈ Q j, ∃ t' ∈ K0, z j ∈ t' ∧ t ∩ s ⊆ t' := fun t ht nz j s hs => by
    obtain ⟨t', ht', hz, c⟩ := sub j s hs _ (ind_cone (P := P) (A := t ∩ s) Set.inter_subset_right)
    obtain ⟨⟨s1, l, hl⟩, m⟩ := H0.meet t ht t' ht'
    have := ind_in hl Set.inter_subset_left (sf_zero hl s1 (m _ (ind_cone Set.inter_subset_left) c))
    exact ⟨t', ht', hz, fun i hi => (this hi).2⟩
  have k3 : ∀ t ∈ K0, (∀ j, z j ∉ t) → ∀ j, ∀ s ∈ Q j, SF P t (t ∩ s) ∧ SF P s (s ∩ t) := fun t ht nz j s hs => by
    obtain ⟨t', ht', hz, c⟩ := k2 t ht nz j s hs
    have hu := link j t ht (nz j) t' ht' hz
    have e1 : t ∩ t' ∩ s = t ∩ s := Set.Subset.antisymm (fun i hi => ⟨hi.1.1, hi.2⟩) fun i hi => ⟨⟨hi.1, c hi⟩, hi.2⟩
    have e2 : s ∩ (t ∩ t') = s ∩ t := Set.Subset.antisymm (fun i hi => ⟨hi.1, hi.2.1⟩) fun i hi => ⟨hi.1, hi.2, c ⟨hi.2, hi.1⟩⟩
    exact ⟨(H0.meet t ht t' ht').1.trans (e1 ▸ ((HQ j).meet _ hu s hs).1), e2 ▸ ((HQ j).meet s hs _ hu).1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro F (h | ⟨j, h⟩)
    exacts [H0.pointed F h.1, (HQ j).pointed F h]
  · rintro F (h | ⟨j, h⟩) G hG
    exacts [.inl ⟨H0.face F h.1 G hG, fun j k => h.2 j (hG.1 k)⟩, .inr ⟨j, (HQ j).face F h G hG⟩]
  · rintro F (h | ⟨j, h⟩) v hv
    exacts [.inl ⟨H0.ray F h.1 v hv, fun j k => h.2 j (by rw [Set.mem_singleton_iff.1 k]; exact hv)⟩, .inr ⟨j, (HQ j).ray F h v hv⟩]
  · rintro F (h | ⟨i, h⟩) G (h' | ⟨j, h'⟩)
    · exact H0.meet F h.1 G h'.1
    · exact ⟨(k3 F h.1 h.2 j G h').1, k1 F h.1 h.2 j G h'⟩
    · exact ⟨(k3 G h'.1 h'.2 i F h).2, fun x a b => by rw [Set.inter_comm]; exact k1 G h'.1 h'.2 i F h x b a⟩
    · by_cases q : i = j
      · subst q; exact (HQ i).meet F h G h'
      · obtain ⟨a, b⟩ := ap i j q F h G h'
        rw [a]; exact ⟨(HQ i).pointed F h, fun x c d => by rw [b x c d]; exact PL.M6.Secant.cone_zero⟩

/-- An injective change of the names. -/
theorem Cx.map {M : Type} [Fintype M] {P' : M → E} {j : N → M} (hj : Function.Injective j) (hP : ∀ i, P' (j i) = P i) {K : Set (Set N)} (H : Cx P K) : Cx P' ((fun s => j '' s) '' K) := by
  have sf : ∀ {F G : Set N}, SF P F G → SF P' (j '' F) (j '' G) := fun {F G} ⟨a, l, hl⟩ => ⟨Set.image_mono a, l, by
    rintro _ ⟨v, hv, rfl⟩; rw [hP]; exact ⟨(hl v hv).1, (hl v hv).2.trans (hj.mem_set_image).symm⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩; have := sf (H.pointed F hF); rwa [Set.image_empty] at this
  · rintro _ ⟨F, hF, rfl⟩ G ⟨a, l, hl⟩
    obtain ⟨G', s, rfl⟩ := Set.subset_image_iff.1 a
    exact ⟨G', H.face F hF G' ⟨s, l, fun v hv => by have := hl _ ⟨v, hv, rfl⟩; rw [hP] at this; exact ⟨this.1, this.2.trans hj.mem_set_image⟩⟩, rfl⟩
  · rintro _ ⟨F, hF, rfl⟩ _ ⟨v, hv, rfl⟩; exact ⟨{v}, H.ray F hF v hv, Set.image_singleton⟩
  · rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
    beta_reduce
    rw [← Set.image_inter hj]
    refine ⟨sf (H.meet F hF G hG).1, fun x a b => ?_⟩
    have back : ∀ {s : Set N} {x : E}, x ∈ cone P' (j '' s) ↔ x ∈ cone P s := fun {s x} => by
      constructor
      · intro h
        obtain ⟨w, w0, w1, rfl⟩ := cone_supp h
        have : ∑ i, w i • P' i = ∑ i, w (j i) • P i := by
          refine (Fintype.sum_of_injective j hj _ _ (fun q hq => ?_) fun i => by rw [hP]).symm
          rw [show w q = 0 by by_contra k; obtain ⟨i, -, r⟩ := w1 q (mem_supp.2 k); exact hq ⟨i, r⟩, zero_smul]
        rw [this]
        exact mem_cone_of (fun i => w0 _) fun i hi => by
          obtain ⟨i', a, r⟩ := w1 (j i) (mem_supp.2 (mem_supp (f := fun i => w (j i)) |>.1 hi)); exact hj r ▸ a
      · intro h
        obtain ⟨w, w0, w1, rfl⟩ := cone_supp h
        have : ∑ i, w i • P i = ∑ q, Function.extend j w 0 q • P' q := by rw [ext_sum hj]; simp only [hP]
        rw [this]
        exact mem_cone_of (ext_nn hj w0) fun q hq => by
          obtain ⟨i, hi, rfl⟩ := (ext_supp_mem hj w q).1 hq; exact ⟨i, w1 i hi, rfl⟩
    rw [back] at a b ⊢; exact (H.meet F hF G hG).2 x a b

/-- All subsets of an independent set of generators are faces. -/
theorem li_face {σ : Set N} (li : LinearIndependent ℝ fun i : σ => P i) {τ : Set N} (h : τ ⊆ σ) : SF P σ τ := by
  let l0 : Submodule.span ℝ (Set.range fun i : σ => P i) →ₗ[ℝ] ℝ := (Finsupp.linearCombination ℝ fun i : σ => if (i : N) ∈ τ then (0 : ℝ) else 1) ∘ₗ li.repr
  obtain ⟨l, hl⟩ := LinearMap.exists_extend l0
  refine ⟨h, l, fun v hv => ?_⟩
  have : l (P v) = if v ∈ τ then (0 : ℝ) else 1 := by
    have m : P v ∈ Submodule.span ℝ (Set.range fun i : σ => P i) := Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
    have e : l (P v) = l0 ⟨P v, m⟩ := by rw [← hl]; rfl
    rw [e]
    show Finsupp.linearCombination ℝ _ (li.repr ⟨P v, m⟩) = _
    rw [li.repr_eq_single ⟨v, hv⟩ ⟨P v, m⟩ rfl]; simp
  rw [this]
  by_cases q : v ∈ τ <;> simp [q]

theorem coneOf_iff {F : Finset N} {x : E} : x ∈ coneOf P F ↔ x ∈ cone P (F : Set N) :=
  ⟨fun ⟨a, a0, s, e⟩ => by rw [e]; exact mem_cone_of a0 fun i hi => s hi, fun h => by obtain ⟨w, w0, w1, e⟩ := cone_supp h; exact ⟨w, w0, fun i hi => w1 i hi, e⟩⟩

theorem sf_iff {F G : Finset N} : IsFace P F G ↔ SF P (F : Set N) G := ⟨fun h => ⟨Finset.coe_subset.2 h.1, h.2⟩, fun h => ⟨Finset.coe_subset.1 h.1, h.2⟩⟩

/-- the faces of the cells of `A`, and the simplicial cones into which the order divides the cells of `B` -/
def PulledPart [LinearOrder N] (P : N → E) (A B : Set (Finset N)) : Set (Set N) :=
  {G | ∃ C ∈ A, SF P (C : Set N) G} ∪ {G | ∃ D ∈ B, ∃ σ : Finset N, G = σ ∧ Pull (Faces P (A ∪ B)) D σ}

/-- **Some cells are divided by an order, the others are kept.** Source: "The frusta of the collar are divided in (4). Divide all other cells into simplices without new vertices, by an order of the names".
`A` are the cells that are kept, `B` the others; the common faces of the two kinds are simplicial (`s1`). -/
theorem pull_cx [LinearOrder N] {A B : Set (Finset N)} (H : IsFan P (A ∪ B)) (s1 : ∀ C ∈ A, ∀ D ∈ B, ∀ τ : Set N, τ ⊆ C → τ ⊆ D → SF P (C : Set N) τ) (r1 : ∀ C ∈ A, ∀ v ∈ C, SF P (C : Set N) {v}) : Cx P (PulledPart P A B) := by
  obtain ⟨u1, -, u3, -⟩ := pulling_cones H
  have K := H.cells
  have fin : ∀ G : Set N, ∃ g : Finset N, (g : Set N) = G := fun G => ⟨Finset.univ.filter (· ∈ G), by ext; simp⟩
  have pull_sub : ∀ {D σ : Finset N}, Pull (Faces P (A ∪ B)) D σ → ∀ τ : Set N, τ ⊆ σ → ∃ τ' : Finset N, τ = τ' ∧ Pull (Faces P (A ∪ B)) D τ' := fun {D σ} h τ s => by
    obtain ⟨τ', rfl⟩ := fin τ; exact ⟨τ', rfl, (u3 D σ h).2.2 τ' (Finset.coe_subset.1 s)⟩
  have li : ∀ {D σ : Finset N}, Pull (Faces P (A ∪ B)) D σ → ∀ τ : Set N, τ ⊆ σ → SF P (σ : Set N) τ := fun {D σ} h τ s => li_face (σ := (σ : Set N)) (u3 D σ h).2.1 s
  have mix : ∀ C ∈ A, ∀ G : Set N, SF P (C : Set N) G → ∀ D ∈ B, ∀ σ : Finset N, Pull (Faces P (A ∪ B)) D σ → SF P G (G ∩ σ) ∧ ∀ x, x ∈ cone P G → x ∈ cone P (σ : Set N) → x ∈ cone P (G ∩ σ) := fun C hC G hG D hD σ hσ => by
    have sD : (σ : Set N) ⊆ D := Finset.coe_subset.2 (u3 D σ hσ).1
    refine ⟨?_, fun x a b => ?_⟩
    · have := (s1 C hC D hD (G ∩ σ) (Set.inter_subset_left.trans hG.1) (Set.inter_subset_right.trans sD)).sub_cell hG.1
      rwa [← Set.inter_assoc, Set.inter_self] at this
    · obtain ⟨m1, m2⟩ := H.meet D (.inr hD) C (.inl hC)
      obtain ⟨s2, l, hl⟩ := sf_iff.1 m1
      have xm : x ∈ cone P ((D ∩ C : Finset N) : Set N) := coneOf_iff.1 (m2 ⟨coneOf_iff.2 (cone_le sD b), coneOf_iff.2 (cone_le hG.1 a)⟩)
      have x1 : x ∈ cone P ((σ : Set N) ∩ ((D ∩ C : Finset N) : Set N)) := in_sf (fun v hv => hl v (sD hv)) b (sf_zero hl s2 xm)
      have x1 : x ∈ cone P ((σ : Set N) ∩ C) := by
        refine cone_le ?_ x1
        exact fun i hi => ⟨hi.1, Finset.mem_coe.2 (Finset.mem_inter.1 (Finset.mem_coe.1 hi.2)).2⟩
      obtain ⟨s3, l', hl'⟩ := s1 C hC D hD ((σ : Set N) ∩ C) Set.inter_subset_right (Set.inter_subset_left.trans sD)
      have x2 := in_sf (fun v hv => hl' v (hG.1 hv)) a (sf_zero hl' s3 x1)
      refine cone_le ?_ x2
      exact fun i hi => ⟨hi.1, hi.2.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro F (⟨C, hC, h⟩ | ⟨D, hD, σ, rfl, h⟩)
    · have := (sf_iff.1 (H.pointed C (.inl hC))).sub_cell h.1; rwa [Finset.coe_empty, Set.inter_empty] at this
    · exact li h ∅ (Set.empty_subset _)
  · rintro F (⟨C, hC, h⟩ | ⟨D, hD, σ, rfl, h⟩) G hG
    · exact .inl ⟨C, hC, h.trans hG⟩
    · exact .inr ⟨D, hD, pull_sub h G hG.1⟩
  · rintro F (⟨C, hC, h⟩ | ⟨D, hD, σ, rfl, h⟩) v hv
    · exact .inl ⟨C, hC, r1 C hC v (h.1 hv)⟩
    · exact .inr ⟨D, hD, pull_sub h {v} (Set.singleton_subset_iff.2 hv)⟩
  · rintro F (⟨C, hC, h⟩ | ⟨D, hD, σ, rfl, h⟩) G (⟨C', hC', h'⟩ | ⟨D', hD', σ', rfl, h'⟩)
    · obtain ⟨f, rfl⟩ := fin F
      obtain ⟨g, rfl⟩ := fin G
      obtain ⟨m1, m2⟩ := K.meet f ⟨C, .inl hC, sf_iff.2 h⟩ g ⟨C', .inl hC', sf_iff.2 h'⟩
      rw [← Finset.coe_inter]
      exact ⟨sf_iff.1 m1, fun x a b => coneOf_iff.1 (m2 ⟨coneOf_iff.2 a, coneOf_iff.2 b⟩)⟩
    · exact mix C hC F h D' hD' σ' h'
    · obtain ⟨m1, m2⟩ := mix C' hC' G h' D hD σ h
      exact ⟨li h _ Set.inter_subset_left, fun x a b => by rw [Set.inter_comm]; exact m2 x b a⟩
    · refine ⟨li h _ Set.inter_subset_left, fun x a b => ?_⟩
      obtain ⟨w, w0, w1, rfl⟩ := cone_supp a
      obtain ⟨w', w0', w1', e⟩ := cone_supp b
      have := u1 w w' w0 w0' ⟨D, (u3 D σ h).2.2 _ fun i hi => w1 i hi⟩ ⟨D', (u3 D' σ' h').2.2 _ fun i hi => w1' i hi⟩ e
      subst this
      exact mem_cone_of w0 fun i hi => ⟨w1 i hi, w1' i hi⟩

theorem list_of [LinearOrder N] {𝒞 : Set (Finset N)} (h1 : ∀ C ∈ 𝒞, SF P (C : Set N) ∅) (h2 : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, SF P (C : Set N) (C ∩ D) ∧ ∀ y, y ∈ cone P (C : Set N) → y ∈ cone P (D : Set N) → y ∈ cone P (C ∩ D : Set N)) : IsFan P 𝒞 :=
  ⟨fun C hC => sf_iff.2 (by rw [Finset.coe_empty]; exact h1 C hC), fun C hC D hD =>
    ⟨sf_iff.2 (by rw [Finset.coe_inter]; exact (h2 C hC D hD).1), fun y ⟨a, b⟩ => coneOf_iff.2 (by rw [Finset.coe_inter]; exact (h2 C hC D hD).2 y (coneOf_iff.1 a) (coneOf_iff.1 b))⟩⟩

end lists

/-! ### The cells of a projected slab, with the collar of the first end -/

section shells2

variable {W Φ U : Type} [Fintype W] [Fintype Φ] [Fintype U]

/-- One slab, glued to a collar, and its projection. `x`, `l` are the vertices and the facet forms of the slab in `ℝ × ℝ⁴`, `Z` its table, `f0` its first end (the vertices `e a`), `f1` its second end (the box). `π` is a projection along the vector `o`; all forms except the one of the box are positive at `o` (this is the printed condition (eq:grow)). In the projection the first end is the body `c + λ K`, `K` the body with the vertices `d a` in the coordinates `n`, and `c` is an inner point of the slab's first end. -/
structure Shl (x : W → EV 5) (l : Φ → EV 5) (Z : Φ → W → Prop) (f0 f1 : Φ) (e : U → W) (o : EV 5) (π : EV 5 →ₗ[ℝ] E4) (T : Set (Finset U)) (h : Finset U → (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (d : U → Fin 3 → ℝ) (c : E4) (g : E4 →ₗ[ℝ] ℝ) (n : (Fin 3 → ℝ) →ₗ[ℝ] E4) (la : ℝ) : Prop where
  pol : Pol x l
  tab : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w
  up : ∀ f, f ≠ f1 → 0 < l f ⬝ᵥ o
  dn : l f1 ⬝ᵥ o < 0
  po : π o = 0
  ds : ∀ k : EV 5, k ⬝ᵥ o = 0 → ∃ ψ : E4 →ₗ[ℝ] ℝ, ∀ X, ψ (π X) = k ⬝ᵥ X
  z0 : ∀ w, Z f0 w ↔ ∃ v, w = e v
  ne : f0 ≠ f1
  inj : Function.Injective e
  body : Body3 d 0 T h
  ni : Function.Injective n
  gc : g c = 1
  ker : ∀ x, g x = 0 ↔ ∃ z, n z = x
  la1 : 1 < la
  out : ∀ a, π (x (e a)) = c + n (la • d a)
  cl : ∃ C : EV 5, π C = c ∧ l f0 ⬝ᵥ C = 0 ∧ (∀ f, 0 ≤ l f ⬝ᵥ C) ∧ ∀ f, f ≠ f0 → f ≠ f1 → 0 < l f ⬝ᵥ C

/-- the rays: the projected vertices of the slab, and the vertices of the inner body -/
noncomputable def fP (x : W → EV 5) (π : EV 5 →ₗ[ℝ] E4) (d : U → Fin 3 → ℝ) (c : E4) (n : (Fin 3 → ℝ) →ₗ[ℝ] E4) : W ⊕ U → E4 := Sum.elim (fun w => π (x w)) fun a => c + n (d a)

/-- the names of the inner body -/
noncomputable def cK (W U : Type) [Fintype W] [Fintype U] : Finset (W ⊕ U) := Finset.univ.filter fun i => ∃ a, i = .inr a
/-- the names of the frustum of the collar over `B` -/
noncomputable def cFr (e : U → W) (B : Finset U) : Finset (W ⊕ U) := Finset.univ.filter fun i => ∃ a ∈ B, i = .inr a ∨ i = .inl (e a)
/-- the names of the cell of the facet `f` of the slab -/
noncomputable def cC (Z : Φ → W → Prop) (U : Type) [Fintype U] (f : Φ) : Finset (W ⊕ U) := Finset.univ.filter fun i => ∃ w, i = .inl w ∧ Z f w
/-- the cells that are not divided: the body and the frusta -/
def kA (e : U → W) (T : Set (Finset U)) : Set (Finset (W ⊕ U)) := {F | F = cK W U ∨ ∃ B ∈ T, F = cFr e B}
/-- the other cells -/
def dB (Z : Φ → W → Prop) (U : Type) [Fintype U] (f0 f1 : Φ) : Set (Finset (W ⊕ U)) := {F | ∃ f, f ≠ f0 ∧ f ≠ f1 ∧ F = cC Z U f}

theorem mem_cK {i : W ⊕ U} : i ∈ (cK W U : Set (W ⊕ U)) ↔ ∃ a, i = .inr a := by simp [cK]
theorem mem_cFr {e : U → W} {B : Finset U} {i : W ⊕ U} : i ∈ (cFr e B : Set (W ⊕ U)) ↔ ∃ a ∈ B, i = .inr a ∨ i = .inl (e a) := by simp [cFr]
theorem mem_cC {Z : Φ → W → Prop} {f : Φ} {i : W ⊕ U} : i ∈ (cC Z U f : Set (W ⊕ U)) ↔ ∃ w, i = .inl w ∧ Z f w := by simp [cC]

theorem sum_cone {N : Type} [Fintype N] {P : N → E4} {A : Type} [Fintype A] {b : A → ℝ} (b0 : ∀ a, 0 ≤ b a) {nm : A → N} {s : Set N} (hs : ∀ a, b a ≠ 0 → nm a ∈ s) : ∑ a, b a • P (nm a) ∈ cone P s := by
  refine Finset.sum_induction _ (fun x => x ∈ cone P s) (fun _ _ => PL.M6.Secant.cone_add) PL.M6.Secant.cone_zero fun a _ => ?_
  have := mem_cone_of (v := P) (w := fun k => if k = nm a then b a else 0) (fun k => by split_ifs; exacts [b0 a, le_rfl]) (s := s) fun k hk => by
    have k' := (mem_supp (f := fun k => if k = nm a then b a else 0)).1 hk
    by_cases q : k = nm a
    · rw [ite_eq_left q] at k'; rw [q]; exact hs a k'
    · exact absurd (ite_eq_right q) k'
  simpa using this

theorem cone_trans' {N : Type} [Fintype N] {P : N → E4} {s t : Set N} (h : ∀ i ∈ s, P i ∈ cone P t) {x : E4} (hx : x ∈ cone P s) : x ∈ cone P t := by
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
  refine Finset.sum_induction _ (fun x => x ∈ cone P t) (fun _ _ => PL.M6.Secant.cone_add) PL.M6.Secant.cone_zero fun i _ => ?_
  by_cases q : w i = 0
  · rw [q, zero_smul]; exact PL.M6.Secant.cone_zero
  · obtain ⟨b, b0, b1, e⟩ := cone_supp (h i (w1 i (mem_supp.2 q)))
    rw [e, Finset.smul_sum]
    simp only [smul_smul]
    exact sum_cone (nm := id) (fun k => mul_nonneg (w0 i) (b0 k)) fun k hk => b1 k (mem_supp.2 fun z => hk (by rw [z, mul_zero]))

variable {x : W → EV 5} {l : Φ → EV 5} {Z : Φ → W → Prop} {f0 f1 : Φ} {e : U → W} {o : EV 5} {π : EV 5 →ₗ[ℝ] E4} {T : Set (Finset U)} {h : Finset U → (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {d : U → Fin 3 → ℝ} {c : E4} {g : E4 →ₗ[ℝ] ℝ} {n : (Fin 3 → ℝ) →ₗ[ℝ] E4} {la : ℝ}

variable (H : Shl x l Z f0 f1 e o π T h d c g n la)
include H

theorem Shl.gn (z : Fin 3 → ℝ) : g (n z) = 0 := (H.ker _).2 ⟨z, rfl⟩

theorem Shl.hf (B : Finset U) : ∃ m : E4 →ₗ[ℝ] ℝ, m c = 0 ∧ ∀ z, m (n z) = h B z := by
  obtain ⟨n', hn⟩ := LinearMap.exists_leftInverse_of_injective n (LinearMap.ker_eq_bot.2 H.ni)
  refine ⟨h B ∘ₗ n' ∘ₗ (LinearMap.id - g.smulRight c), ?_, fun z => ?_⟩
  · simp [H.gc]
  · have : n' (n z) = z := LinearMap.congr_fun hn z
    simp [H.gn, this]

/-- the values of the forms `α g + β h_B` at the rays of the collar -/
theorem Shl.hv (B : Finset U) (α β : ℝ) : ∃ m : E4 →ₗ[ℝ] ℝ, (∀ a, m (fP x π d c n (.inr a)) = α + β * h B (d a)) ∧ ∀ a, m (fP x π d c n (.inl (e a))) = α + β * (la * h B (d a)) := by
  obtain ⟨m, m1, m2⟩ := H.hf B
  refine ⟨α • g + β • m, fun a => ?_, fun a => ?_⟩
  · show (α • g + β • m) (c + n (d a)) = _
    simp [H.gc, H.gn, m1, m2]
  · show (α • g + β • m) (π (x (e a))) = _
    rw [H.out]; simp [H.gc, H.gn, m1, m2]

/-- the difference of two forms of the slab, as a form after the projection -/
theorem Shl.kf {f f' : Φ} (hf : f ≠ f1) (hf' : f' ≠ f1) : ∃ ψ : E4 →ₗ[ℝ] ℝ, ∀ X, ψ (π X) = (l f' ⬝ᵥ o)⁻¹ * (l f' ⬝ᵥ X) - (l f ⬝ᵥ o)⁻¹ * (l f ⬝ᵥ X) := by
  obtain ⟨ψ, hψ⟩ := H.ds ((l f' ⬝ᵥ o)⁻¹ • l f' - (l f ⬝ᵥ o)⁻¹ • l f) (by
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (H.up f' hf').ne', inv_mul_cancel₀ (H.up f hf).ne', sub_self])
  exact ⟨ψ, fun X => by rw [hψ, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]⟩

theorem Shl.inn (ψ : E4 →ₗ[ℝ] ℝ) (a : U) : ψ (fP x π d c n (.inr a)) = (1 - la⁻¹) * ψ c + la⁻¹ * ψ (π (x (e a))) := by
  have := H.la1
  have q : la ≠ 0 := by positivity
  rw [H.out]; show ψ (c + n (d a)) = _
  simp only [map_add, map_smul, smul_eq_mul]; field_simp; ring

theorem Shl.fle (B : Finset U) (hB : B ∈ T) (a : U) : h B (d a) ≤ 1 ∧ (h B (d a) = 1 ↔ a ∈ B) := by
  have := H.body.form B hB a; rwa [sub_zero] at this

theorem Shl.li {B : Finset U} (hB : B ∈ T) {μ : ℝ} (m0 : μ ≠ 0) : LinearIndependent ℝ fun a : B => c + n (μ • d a) := by
  refine Fintype.linearIndependent_iff.2 fun w hw a => ?_
  rw [sum_chart] at hw
  have s0 : ∑ i, w i = 0 := by have := congrArg g hw; rw [map_add, map_smul, H.gc, H.gn] at this; simpa using this
  rw [s0, zero_smul, zero_add] at hw
  have hw := H.ni (hw.trans (map_zero _).symm)
  simp only [smul_comm _ μ, ← Finset.smul_sum] at hw
  exact affineIndependent_iff.1 (H.body.tri B hB) Finset.univ w s0 ((smul_eq_zero.1 hw).resolve_left m0) a (Finset.mem_univ _)

/-- the rays over one triangle, on one level, are independent -/
theorem Shl.liY {B : Finset U} (hB : B ∈ T) {μ : ℝ} (m0 : μ ≠ 0) {nm : U → W ⊕ U} (hn : ∀ a, fP x π d c n (nm a) = c + n (μ • d a)) : LinearIndependent ℝ fun i : {i | ∃ a ∈ B, i = nm a} => fP x π d c n i := by
  choose s s1 s2 using fun i : {i | ∃ a ∈ B, i = nm a} => i.2
  have := (H.li hB m0).comp (fun i => (⟨s i, s1 i⟩ : B)) fun i i' k => Subtype.ext (by rw [s2 i, s2 i', Subtype.mk.inj k])
  convert this using 1
  funext i; show fP x π d c n i = c + n (μ • d (s i)); rw [← hn, ← s2]

theorem Shl.frO {B : Finset U} (hB : B ∈ T) : SF (fP x π d c n) (cFr e B : Set (W ⊕ U)) {i | ∃ a ∈ B, i = .inl (e a)} := by
  obtain ⟨m, m1, m2⟩ := H.hv B la (-1)
  have l1 := H.la1
  refine ⟨fun i ⟨a, ha, q⟩ => mem_cFr.2 ⟨a, ha, .inr q⟩, m, fun v hv => ?_⟩
  obtain ⟨a, ha, rfl | rfl⟩ := mem_cFr.1 hv
  · rw [m1, (H.fle B hB a).2.2 ha]
    exact ⟨by linarith, fun k => by linarith, fun ⟨_, _, k⟩ => by cases k⟩
  · rw [m2, (H.fle B hB a).2.2 ha]
    exact ⟨by linarith, fun _ => ⟨a, ha, rfl⟩, fun _ => by ring⟩

theorem Shl.frI {B : Finset U} (hB : B ∈ T) : SF (fP x π d c n) (cFr e B : Set (W ⊕ U)) {i | ∃ a ∈ B, i = .inr a} := by
  obtain ⟨m, m1, m2⟩ := H.hv B (-1) 1
  have l1 := H.la1
  refine ⟨fun i ⟨a, ha, q⟩ => mem_cFr.2 ⟨a, ha, .inl q⟩, m, fun v hv => ?_⟩
  obtain ⟨a, ha, rfl | rfl⟩ := mem_cFr.1 hv
  · rw [m1, (H.fle B hB a).2.2 ha]
    exact ⟨by linarith, fun _ => ⟨a, ha, rfl⟩, fun _ => by ring⟩
  · rw [m2, (H.fle B hB a).2.2 ha]
    exact ⟨by linarith, fun k => by linarith, fun ⟨_, _, k⟩ => by cases k⟩

theorem Shl.kI {B : Finset U} (hB : B ∈ T) : SF (fP x π d c n) (cK W U : Set (W ⊕ U)) {i | ∃ a ∈ B, i = .inr a} := by
  obtain ⟨m, m1, m2⟩ := H.hv B 1 (-1)
  refine ⟨fun i ⟨a, ha, q⟩ => mem_cK.2 ⟨a, q⟩, m, fun v hv => ?_⟩
  obtain ⟨a, rfl⟩ := mem_cK.1 hv
  rw [m1]; obtain ⟨p1, p2⟩ := H.fle B hB a
  exact ⟨by linarith, fun k => ⟨a, p2.1 (by linarith), rfl⟩, fun ⟨a', ha', k⟩ => by obtain rfl := Sum.inr.inj k; rw [p2.2 ha']; ring⟩

theorem Shl.sIn {B : Finset U} (hB : B ∈ T) {τ : Set (W ⊕ U)} (hτ : τ ⊆ {i | ∃ a ∈ B, i = .inr a}) : SF (fP x π d c n) {i | ∃ a ∈ B, i = .inr a} τ :=
  li_face (H.liY hB one_ne_zero (nm := .inr) fun a => by rw [one_smul]; rfl) hτ

theorem Shl.sOut {B : Finset U} (hB : B ∈ T) {τ : Set (W ⊕ U)} (hτ : τ ⊆ {i | ∃ a ∈ B, i = .inl (e a)}) : SF (fP x π d c n) {i | ∃ a ∈ B, i = .inl (e a)} τ :=
  li_face (H.liY hB (by have := H.la1; positivity) (nm := fun a => .inl (e a)) fun a => H.out a) hτ

theorem Shl.gpos : ∀ i, (∃ a : U, i = .inr a ∨ i = .inl (e a)) → g (fP x π d c n i) = 1 := by
  rintro i ⟨a, rfl | rfl⟩
  · show g (c + n (d a)) = 1; rw [map_add, H.gc, H.gn, add_zero]
  · show g (π (x (e a))) = 1; rw [H.out, map_add, H.gc, H.gn, add_zero]

theorem Shl.ptC {f : Φ} (hf : f ≠ f1) : SF (fP x π d c n) (cC Z U f : Set (W ⊕ U)) ∅ := by
  obtain ⟨p, hp⟩ := H.pol.pos
  obtain ⟨ψ, hψ⟩ := H.ds (p - ((p ⬝ᵥ o) * (l f ⬝ᵥ o)⁻¹) • l f) (by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, inv_mul_cancel_right₀ (H.up f hf).ne', sub_self])
  refine ⟨Set.empty_subset _, ψ, fun v hv => ?_⟩
  obtain ⟨w, rfl, z⟩ := mem_cC.1 hv
  have : ψ (fP x π d c n (.inl w)) = p ⬝ᵥ x w := by
    show ψ (π (x w)) = _
    rw [hψ, sub_dotProduct, smul_dotProduct, (H.tab f w).2 z, smul_zero, sub_zero]
  rw [this]; exact ⟨(hp w).le, fun k => absurd k (hp w).ne', fun k => k.elim⟩

/-- two cells of the projected slab -/
theorem Shl.mCC {f f' : Φ} (hf : f ≠ f1) (hf' : f' ≠ f1) : SF (fP x π d c n) (cC Z U f : Set (W ⊕ U)) (cC Z U f ∩ cC Z U f') ∧ SF (fP x π d c n) (cC Z U f' : Set (W ⊕ U)) (cC Z U f' ∩ cC Z U f) ∧
    ∀ y, y ∈ cone (fP x π d c n) (cC Z U f : Set (W ⊕ U)) → y ∈ cone (fP x π d c n) (cC Z U f' : Set (W ⊕ U)) → y ∈ cone (fP x π d c n) (cC Z U f ∩ cC Z U f' : Set (W ⊕ U)) := by
  obtain ⟨ψ, hψ⟩ := H.kf hf hf'
  have a := inv_pos.2 (H.up f hf); have a' := inv_pos.2 (H.up f' hf')
  refine meet_of ψ (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨w, rfl, z⟩ := mem_cC.1 hv
    have : ψ (fP x π d c n (.inl w)) = _ := hψ (x w)
    rw [this, (H.tab f w).2 z, mul_zero, sub_zero]
    refine ⟨mul_nonneg a'.le (H.pol.nn f' w), ?_⟩
    rw [mul_eq_zero, or_iff_right a'.ne', H.tab, mem_cC]
    exact ⟨fun k => ⟨w, rfl, k⟩, fun ⟨w', q, k⟩ => Sum.inl.inj q ▸ k⟩
  · obtain ⟨w, rfl, z⟩ := mem_cC.1 hv
    have : ψ (fP x π d c n (.inl w)) = _ := hψ (x w)
    rw [this, (H.tab f' w).2 z, mul_zero, zero_sub]
    have := mul_nonneg a.le (H.pol.nn f w)
    refine ⟨by linarith, ?_⟩
    rw [neg_eq_zero, mul_eq_zero, or_iff_right a.ne', H.tab, mem_cC]
    exact ⟨fun k => ⟨w, rfl, k⟩, fun ⟨w', q, k⟩ => Sum.inl.inj q ▸ k⟩

/-- the form between the first end and another facet -/
theorem Shl.k0 {f : Φ} (hf : f ≠ f0) (hf' : f ≠ f1) : ∃ ψ : E4 →ₗ[ℝ] ℝ, (∀ a, 0 < ψ (fP x π d c n (.inr a))) ∧ (∀ a, 0 ≤ ψ (fP x π d c n (.inl (e a))) ∧ (ψ (fP x π d c n (.inl (e a))) = 0 ↔ (.inl (e a) : W ⊕ U) ∈ (cC Z U f : Set (W ⊕ U)))) ∧
    ∀ v ∈ (cC Z U f : Set (W ⊕ U)), ψ (fP x π d c n v) ≤ 0 ∧ (ψ (fP x π d c n v) = 0 ↔ v ∈ (cC Z U f0 : Set (W ⊕ U))) := by
  obtain ⟨ψ, hψ⟩ := H.kf H.ne hf'
  have a := inv_pos.2 (H.up f0 H.ne); have a' := inv_pos.2 (H.up f hf')
  have ou : ∀ a, 0 ≤ ψ (fP x π d c n (.inl (e a))) ∧ (ψ (fP x π d c n (.inl (e a))) = 0 ↔ (.inl (e a) : W ⊕ U) ∈ (cC Z U f : Set (W ⊕ U))) := fun b => by
    have : ψ (fP x π d c n (.inl (e b))) = _ := hψ (x (e b))
    rw [this, (H.tab f0 _).2 ((H.z0 _).2 ⟨b, rfl⟩), mul_zero, sub_zero]
    refine ⟨mul_nonneg a'.le (H.pol.nn f _), ?_⟩
    rw [mul_eq_zero, or_iff_right a'.ne', H.tab, mem_cC]
    exact ⟨fun k => ⟨_, rfl, k⟩, fun ⟨w', q, k⟩ => Sum.inl.inj q ▸ k⟩
  refine ⟨ψ, fun b => ?_, ou, fun v hv => ?_⟩
  · obtain ⟨C, C1, C2, -, C3⟩ := H.cl
    rw [H.inn, ← C1, hψ C, C2, mul_zero, sub_zero]
    have l1 := H.la1
    have q1 : la⁻¹ < 1 := inv_lt_one_of_one_lt₀ l1
    have q2 : 0 < la⁻¹ := by positivity
    have := mul_nonneg q2.le (ou b).1
    have q3 := mul_pos (sub_pos.2 q1) (mul_pos a' (C3 f hf hf'))
    exact add_pos_of_pos_of_nonneg q3 this
  · obtain ⟨w, rfl, z⟩ := mem_cC.1 hv
    have : ψ (fP x π d c n (.inl w)) = _ := hψ (x w)
    rw [this, (H.tab f w).2 z, mul_zero, zero_sub]
    have := mul_nonneg a.le (H.pol.nn f0 w)
    refine ⟨by linarith, ?_⟩
    rw [neg_eq_zero, mul_eq_zero, or_iff_right a.ne', H.tab, mem_cC]
    exact ⟨fun k => ⟨w, rfl, k⟩, fun ⟨w', q, k⟩ => Sum.inl.inj q ▸ k⟩

theorem Shl.mKC {f : Φ} (hf : f ≠ f0) (hf' : f ≠ f1) {y : E4} (a : y ∈ cone (fP x π d c n) (cK W U : Set (W ⊕ U))) (b : y ∈ cone (fP x π d c n) (cC Z U f : Set (W ⊕ U))) : y ∈ cone (fP x π d c n) (∅ : Set (W ⊕ U)) := by
  obtain ⟨ψ, h1, -, h3⟩ := H.k0 hf hf'
  have hk : ∀ v ∈ (cK W U : Set (W ⊕ U)), 0 ≤ ψ (fP x π d c n v) ∧ (ψ (fP x π d c n v) = 0 ↔ v ∈ (∅ : Set (W ⊕ U))) := fun v hv => by
    obtain ⟨u, rfl⟩ := mem_cK.1 hv; exact ⟨(h1 u).le, fun k => absurd k (h1 u).ne', fun k => k.elim⟩
  have p1 := cone_nn (fun v hv => (hk v hv).1) a
  have p2 := cone_nn (l := -ψ) (fun v hv => by rw [LinearMap.neg_apply]; linarith [(h3 v hv).1]) b
  rw [LinearMap.neg_apply] at p2
  have := in_sf hk a (by linarith); rwa [Set.inter_empty] at this

theorem Shl.mFC {B : Finset U} (hB : B ∈ T) {f : Φ} (hf : f ≠ f0) (hf' : f ≠ f1) : SF (fP x π d c n) (cFr e B : Set (W ⊕ U)) (cFr e B ∩ cC Z U f) ∧ SF (fP x π d c n) (cC Z U f : Set (W ⊕ U)) (cC Z U f ∩ cFr e B) ∧
    ∀ y, y ∈ cone (fP x π d c n) (cFr e B : Set (W ⊕ U)) → y ∈ cone (fP x π d c n) (cC Z U f : Set (W ⊕ U)) → y ∈ cone (fP x π d c n) (cFr e B ∩ cC Z U f : Set (W ⊕ U)) := by
  obtain ⟨ψ, h1, h2, h3⟩ := H.k0 hf hf'
  have hk : ∀ v ∈ (cFr e B : Set (W ⊕ U)), 0 ≤ ψ (fP x π d c n v) ∧ (ψ (fP x π d c n v) = 0 ↔ v ∈ (cC Z U f : Set (W ⊕ U))) := fun v hv => by
    obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 hv
    · exact ⟨(h1 u).le, fun k => absurd k (h1 u).ne', fun k => by obtain ⟨w, q, -⟩ := mem_cC.1 k; cases q⟩
    · exact h2 u
  refine ⟨⟨Set.inter_subset_left, ψ, fun v hv => ⟨(hk v hv).1, (hk v hv).2.trans ⟨fun k => ⟨hv, k⟩, fun k => k.2⟩⟩⟩, ?_, fun y a b => ?_⟩
  · obtain ⟨m, m1, m2⟩ := H.hv B la (-1)
    have l1 := H.la1
    have s1 : SF (fP x π d c n) (cC Z U f : Set (W ⊕ U)) (cC Z U f ∩ cC Z U f0) := (H.mCC hf' H.ne).1
    refine s1.trans ⟨fun i hi => ?_, m, fun v hv => ?_⟩
    · obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 hi.2
      · obtain ⟨w, q, -⟩ := mem_cC.1 hi.1; cases q
      · exact ⟨hi.1, mem_cC.2 ⟨_, rfl, (H.z0 _).2 ⟨u, rfl⟩⟩⟩
    · obtain ⟨w, rfl, z⟩ := mem_cC.1 hv.2
      obtain ⟨u, rfl⟩ := (H.z0 w).1 z
      rw [m2]; obtain ⟨p1, p2⟩ := H.fle B hB u
      refine ⟨by nlinarith, fun k => ⟨hv.1, mem_cFr.2 ⟨u, p2.1 (by nlinarith), .inr rfl⟩⟩, fun k => ?_⟩
      obtain ⟨u', hu', q | q⟩ := mem_cFr.1 k.2
      · cases q
      · obtain rfl := H.inj (Sum.inl.inj q); rw [p2.2 hu']; ring
  · have p1 := cone_nn (fun v hv => (hk v hv).1) a
    have p2 := cone_nn (l := -ψ) (fun v hv => by rw [LinearMap.neg_apply]; linarith [(h3 v hv).1]) b
    rw [LinearMap.neg_apply] at p2
    exact in_sf hk a (by linarith)

theorem Shl.mKF {B : Finset U} (hB : B ∈ T) : SF (fP x π d c n) (cK W U : Set (W ⊕ U)) (cK W U ∩ cFr e B) ∧ SF (fP x π d c n) (cFr e B : Set (W ⊕ U)) (cFr e B ∩ cK W U) ∧
    ∀ y, y ∈ cone (fP x π d c n) (cK W U : Set (W ⊕ U)) → y ∈ cone (fP x π d c n) (cFr e B : Set (W ⊕ U)) → y ∈ cone (fP x π d c n) (cK W U ∩ cFr e B : Set (W ⊕ U)) := by
  obtain ⟨m, m1, m2⟩ := H.hv B 1 (-1)
  have l1 := H.la1
  refine meet_of m (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨u, rfl⟩ := mem_cK.1 hv
    rw [m1, mem_cFr]; obtain ⟨p1, p2⟩ := H.fle B hB u
    refine ⟨by linarith, fun k => ⟨u, p2.1 (by linarith), .inl rfl⟩, ?_⟩
    rintro ⟨u', hu', q | q⟩
    · obtain rfl := Sum.inr.inj q; rw [p2.2 hu']; ring
    · cases q
  · obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 hv
    · rw [m1, (H.fle B hB u).2.2 hu, mem_cK]; exact ⟨by linarith, fun _ => ⟨u, rfl⟩, fun _ => by ring⟩
    · rw [m2, (H.fle B hB u).2.2 hu, mem_cK]; exact ⟨by linarith, fun k => by linarith, fun ⟨_, k⟩ => by cases k⟩

theorem Shl.mFF {B B' : Finset U} (hB : B ∈ T) (hB' : B' ∈ T) : SF (fP x π d c n) (cFr e B : Set (W ⊕ U)) (cFr e B ∩ cFr e B') ∧ SF (fP x π d c n) (cFr e B' : Set (W ⊕ U)) (cFr e B' ∩ cFr e B) ∧
    ∀ y, y ∈ cone (fP x π d c n) (cFr e B : Set (W ⊕ U)) → y ∈ cone (fP x π d c n) (cFr e B' : Set (W ⊕ U)) → y ∈ cone (fP x π d c n) (cFr e B ∩ cFr e B' : Set (W ⊕ U)) := by
  obtain ⟨m, m1, m2⟩ := H.hv B 0 1
  obtain ⟨m', m1', m2'⟩ := H.hv B' 0 1
  have l1 := H.la1
  have im : ∀ {B : Finset U} {u : U}, ((.inr u : W ⊕ U) ∈ (cFr e B : Set (W ⊕ U)) ↔ u ∈ B) ∧ ((.inl (e u) : W ⊕ U) ∈ (cFr e B : Set (W ⊕ U)) ↔ u ∈ B) := fun {B u} => by
    rw [mem_cFr, mem_cFr]
    refine ⟨⟨?_, fun k => ⟨u, k, .inl rfl⟩⟩, ⟨?_, fun k => ⟨u, k, .inr rfl⟩⟩⟩
    · rintro ⟨u', hu', q | q⟩
      · obtain rfl := Sum.inr.inj q; exact hu'
      · cases q
    · rintro ⟨u', hu', q | q⟩
      · cases q
      · obtain rfl := H.inj (Sum.inl.inj q); exact hu'
  refine meet_of (m - m') (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 hv
    · rw [LinearMap.sub_apply, m1, m1', (H.fle B hB u).2.2 hu, im.1, ← (H.fle B' hB' u).2]
      exact ⟨by linarith [(H.fle B' hB' u).1], fun k => by linarith, fun k => by rw [k]; ring⟩
    · rw [LinearMap.sub_apply, m2, m2', (H.fle B hB u).2.2 hu, im.2, ← (H.fle B' hB' u).2]
      exact ⟨by nlinarith [(H.fle B' hB' u).1], fun k => by nlinarith [(H.fle B' hB' u).1], fun k => by rw [k]; ring⟩
  · obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 hv
    · rw [LinearMap.sub_apply, m1, m1', (H.fle B' hB' u).2.2 hu, im.1, ← (H.fle B hB u).2]
      exact ⟨by linarith [(H.fle B hB u).1], fun k => by linarith, fun k => by rw [k]; ring⟩
    · rw [LinearMap.sub_apply, m2, m2', (H.fle B' hB' u).2.2 hu, im.2, ← (H.fle B hB u).2]
      exact ⟨by nlinarith [(H.fle B hB u).1], fun k => by nlinarith [(H.fle B hB u).1], fun k => by rw [k]; ring⟩

/-- **The projection of the slab with its collar.** Source: "The projection of this slab divides the enlarged box, outside the first end of the slab, into cells. … The frustum from D_j to 2D_j projects to a homothetic collar of D_j, with one frustum over each triangle of the boundary." The cells — the body, the frusta of its collar, and the projected facets of the slab — are pointed, and two of them meet in a common face. -/
theorem Shl.cells [LinearOrder (W ⊕ U)] : IsFan (fP x π d c n) (kA e T ∪ dB Z U f0 f1) := by
  have pK : SF (fP x π d c n) (cK W U : Set (W ⊕ U)) ∅ := ⟨Set.empty_subset _, g, fun v hv => by
    obtain ⟨a, rfl⟩ := mem_cK.1 hv; rw [H.gpos _ ⟨a, .inl rfl⟩]; exact ⟨zero_le_one, fun k => absurd k one_ne_zero, fun k => k.elim⟩⟩
  have pF : ∀ B, SF (fP x π d c n) (cFr e B : Set (W ⊕ U)) ∅ := fun B => ⟨Set.empty_subset _, g, fun v hv => by
    obtain ⟨a, -, q⟩ := mem_cFr.1 hv; rw [H.gpos _ ⟨a, q⟩]; exact ⟨zero_le_one, fun k => absurd k one_ne_zero, fun k => k.elim⟩⟩
  have eKC : ∀ f, (cK W U : Set (W ⊕ U)) ∩ cC Z U f = ∅ := fun f => Set.eq_empty_of_forall_notMem fun i ⟨a, b⟩ => by
    obtain ⟨u, rfl⟩ := mem_cK.1 a; obtain ⟨w, q, -⟩ := mem_cC.1 b; cases q
  have self : ∀ C : Set (W ⊕ U), SF (fP x π d c n) C (C ∩ C) ∧ ∀ y, y ∈ cone (fP x π d c n) C → y ∈ cone (fP x π d c n) C → y ∈ cone (fP x π d c n) (C ∩ C) := fun C => by
    rw [Set.inter_self]; exact ⟨⟨subset_rfl, 0, fun v hv => ⟨le_rfl, fun _ => hv, fun _ => rfl⟩⟩, fun y a _ => a⟩
  refine list_of ?_ ?_
  · rintro C ((rfl | ⟨B, hB, rfl⟩) | ⟨f, hf, hf', rfl⟩)
    exacts [pK, pF B, H.ptC hf']
  · rintro C ((rfl | ⟨B, hB, rfl⟩) | ⟨f, hf, hf', rfl⟩) D ((rfl | ⟨B', hB', rfl⟩) | ⟨f2, hf2, hf2', rfl⟩)
    · exact self _
    · exact ⟨(H.mKF hB').1, (H.mKF hB').2.2⟩
    · rw [eKC]; exact ⟨pK, fun y a b => H.mKC hf2 hf2' a b⟩
    · exact ⟨(H.mKF hB).2.1, fun y a b => by rw [Set.inter_comm]; exact (H.mKF hB).2.2 y b a⟩
    · exact ⟨(H.mFF hB hB').1, (H.mFF hB hB').2.2⟩
    · exact ⟨(H.mFC hB hf2 hf2').1, (H.mFC hB hf2 hf2').2.2⟩
    · rw [Set.inter_comm, eKC]; exact ⟨H.ptC hf', fun y a b => H.mKC hf hf' b a⟩
    · exact ⟨(H.mFC hB' hf hf').2.1, fun y a b => by rw [Set.inter_comm]; exact (H.mFC hB' hf hf').2.2 y b a⟩
    · exact ⟨(H.mCC hf' hf2').1, (H.mCC hf' hf2').2.2⟩

/-- the filling: the body and the frusta with their faces, and the simplices of the other cells -/
theorem Shl.fill_cx [LinearOrder (W ⊕ U)] : Cx (fP x π d c n) (PulledPart (fP x π d c n) (kA e T) (dB Z U f0 f1)) := by
  refine pull_cx H.cells ?_ ?_
  · rintro C (rfl | ⟨B, hB, rfl⟩) D ⟨f, hf, hf', rfl⟩ τ t1 t2
    · have : τ = ∅ := Set.eq_empty_of_forall_notMem fun i hi => by
        obtain ⟨u, rfl⟩ := mem_cK.1 (t1 hi); obtain ⟨w, q, -⟩ := mem_cC.1 (t2 hi); cases q
      rw [this, ← Finset.coe_empty]; exact sf_iff.1 (H.cells.pointed _ (.inl (.inl rfl)))
    · refine (H.frO hB).trans (H.sOut hB fun i hi => ?_)
      obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 (t1 hi)
      · obtain ⟨w, q, -⟩ := mem_cC.1 (t2 hi); cases q
      · exact ⟨u, hu, rfl⟩
  · rintro C (rfl | ⟨B, hB, rfl⟩) v hv
    · obtain ⟨u, rfl⟩ := mem_cK.1 (Finset.mem_coe.2 hv)
      obtain ⟨B, hB, hu⟩ := H.body.vert u
      exact (H.kI hB).trans (H.sIn hB (Set.singleton_subset_iff.2 ⟨u, hu, rfl⟩))
    · obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 (Finset.mem_coe.2 hv)
      · exact (H.frI hB).trans (H.sIn hB (Set.singleton_subset_iff.2 ⟨u, hu, rfl⟩))
      · exact (H.frO hB).trans (H.sOut hB (Set.singleton_subset_iff.2 ⟨u, hu, rfl⟩))

end shells2

/-! ### The filling covers the box, its boundary, and its table -/

section shells3

variable {W Φ U : Type} [Fintype W] [Fintype Φ] [Fintype U] {x : W → EV 5} {l : Φ → EV 5} {Z : Φ → W → Prop} {f0 f1 : Φ} {e : U → W} {o : EV 5} {π : EV 5 →ₗ[ℝ] E4} {T : Set (Finset U)} {h : Finset U → (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {d : U → Fin 3 → ℝ} {c : E4} {g : E4 →ₗ[ℝ] ℝ} {n : (Fin 3 → ℝ) →ₗ[ℝ] E4} {la : ℝ}

variable (H : Shl x l Z f0 f1 e o π T h d c g n la)
include H

theorem Shl.inC {f : Φ} {X : EV 5} (h0 : ∀ f', 0 ≤ l f' ⬝ᵥ X) (z : l f ⬝ᵥ X = 0) : π X ∈ cone (fP x π d c n) (cC Z U f : Set (W ⊕ U)) := by
  obtain ⟨b, b0, rfl⟩ := H.pol.comp X h0
  have s : π (∑ w, b w • x w) = ∑ w, b w • fP x π d c n (.inl w) := by rw [map_sum]; exact Finset.sum_congr rfl fun w _ => map_smul _ _ _
  rw [s]
  refine sum_cone b0 fun w hw => mem_cC.2 ⟨w, rfl, (H.tab f w).1 ?_⟩
  rw [dotProduct_sum] at z
  have nn : ∀ w ∈ Finset.univ, 0 ≤ l f ⬝ᵥ b w • x w := fun w _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (b0 w) (H.pol.nn f w)
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 z w (Finset.mem_univ w)
  rw [dotProduct_smul, smul_eq_mul] at this; exact (mul_eq_zero.1 this).resolve_left hw

theorem Shl.outC {f : Φ} {y : E4} (hy : y ∈ cone (fP x π d c n) (cC Z U f : Set (W ⊕ U))) : ∃ X, y = π X ∧ (∀ f', 0 ≤ l f' ⬝ᵥ X) ∧ l f ⬝ᵥ X = 0 := by
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp hy
  refine ⟨∑ v, w (.inl v) • x v, ?_, fun f' => ?_, ?_⟩
  · rw [Fintype.sum_sum_type, map_sum]
    have : ∀ a, w (.inr a) = 0 := fun a => by
      by_contra q; obtain ⟨v, k, -⟩ := mem_cC.1 (w1 _ (mem_supp.2 q)); cases k
    simp only [this, zero_smul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun v _ => (map_smul _ _ _).symm
  · rw [dotProduct_sum]; exact Finset.sum_nonneg fun v _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (w0 _) (H.pol.nn f' v)
  · rw [dotProduct_sum]; refine Finset.sum_eq_zero fun v _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    by_cases q : w (.inl v) = 0
    · rw [q, zero_mul]
    · obtain ⟨v', k, z⟩ := mem_cC.1 (w1 _ (mem_supp.2 q)); obtain rfl := Sum.inl.inj k; rw [(H.tab f v).2 z, mul_zero]

theorem Shl.toBox {X : EV 5} (h0 : ∀ f, 0 ≤ l f ⬝ᵥ X) : π X ∈ cone (fP x π d c n) (cC Z U f1 : Set (W ⊕ U)) := by
  have dn := H.dn
  set t := (l f1 ⬝ᵥ X) / (-(l f1 ⬝ᵥ o)) with ht
  have t0 : 0 ≤ t := div_nonneg (h0 f1) (by linarith)
  have e0 : t * (l f1 ⬝ᵥ o) = -(l f1 ⬝ᵥ X) := by rw [ht, div_neg, neg_mul, div_mul_cancel₀ _ dn.ne]
  have e1 : l f1 ⬝ᵥ (X + t • o) = 0 := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul, e0, add_neg_cancel]
  have : π X = π (X + t • o) := by rw [map_add, map_smul, H.po, smul_zero, add_zero]
  rw [this]
  refine H.inC (fun f => ?_) e1
  by_cases q : f = f1
  · rw [q, e1]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; exact add_nonneg (h0 f) (mul_nonneg t0 (H.up f q).le)

/-- Over each point of the box there is a facet of the slab: the graph of the function `t(x)` of the print. -/
theorem Shl.fromBox {y : E4} (hy : y ∈ cone (fP x π d c n) (cC Z U f1 : Set (W ⊕ U))) : ∃ f, f ≠ f1 ∧ y ∈ cone (fP x π d c n) (cC Z U f : Set (W ⊕ U)) := by
  obtain ⟨X, rfl, h0, h1⟩ := H.outC hy
  have : Nonempty {f // f ≠ f1} := ⟨⟨f0, H.ne⟩⟩
  obtain ⟨⟨f, hf⟩, hm⟩ := Finite.exists_min fun f : {f // f ≠ f1} => (l f ⬝ᵥ X) / (l f ⬝ᵥ o)
  set t := (l f ⬝ᵥ X) / (l f ⬝ᵥ o) with ht
  have t0 : 0 ≤ t := div_nonneg (h0 f) (H.up f hf).le
  have e : π X = π (X - t • o) := by rw [map_sub, map_smul, H.po, smul_zero, sub_zero]
  refine ⟨f, hf, ?_⟩; rw [e]
  refine H.inC (fun f' => ?_) ?_
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    by_cases q : f' = f1
    · rw [q]; have := mul_nonneg t0 (neg_pos.2 H.dn).le; have := h0 f1; linarith
    · have p := H.up f' q
      have k : t * (l f' ⬝ᵥ o) ≤ l f' ⬝ᵥ X := (le_div_iff₀ p).1 (hm ⟨f', q⟩)
      linarith
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ht, div_mul_cancel₀ _ (H.up f hf).ne', sub_self]

theorem Shl.rayBox (i : W ⊕ U) : fP x π d c n i ∈ cone (fP x π d c n) (cC Z U f1 : Set (W ⊕ U)) := by
  rcases i with w | a
  · exact H.toBox (X := x w) fun f => H.pol.nn f w
  · obtain ⟨C, C1, -, C2, -⟩ := H.cl
    have l1 := H.la1
    have q : la ≠ 0 := by positivity
    have : fP x π d c n (.inr a) = π ((1 - la⁻¹) • C + la⁻¹ • x (e a)) := by
      rw [map_add, map_smul, map_smul, C1, H.out]
      show c + n (d a) = _
      rw [map_smul, smul_add, smul_smul, inv_mul_cancel₀ q, one_smul, sub_smul, one_smul]; abel
    rw [this]; refine H.toBox fun f => ?_
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have q1 : la⁻¹ < 1 := inv_lt_one_of_one_lt₀ l1
    have q2 : 0 < la⁻¹ := by positivity
    exact add_nonneg (mul_nonneg (by linarith) (C2 f)) (mul_nonneg q2.le (H.pol.nn f _))

/-- The body and the frusta of the collar fill the first end of the slab. -/
theorem Shl.collar {y : E4} (hy : y ∈ cone (fP x π d c n) (cC Z U f0 : Set (W ⊕ U))) : ∃ C ∈ kA e T, y ∈ cone (fP x π d c n) (C : Set (W ⊕ U)) := by
  let _ : LinearOrder U := LinearOrder.lift' (Fintype.equivFin U) (Equiv.injective _)
  obtain ⟨w, w0, w1, rfl⟩ := cone_supp hy
  have l1 := H.la1
  have s1 : ∑ i, w i • fP x π d c n i = ∑ a, w (.inl (e a)) • (c + n (la • d a)) := by
    refine (Fintype.sum_of_injective (fun a => (.inl (e a) : W ⊕ U)) (fun a b k => H.inj (Sum.inl.inj k)) _ _ (fun i hi => ?_) fun a => ?_).symm
    · rw [show w i = 0 by by_contra q; obtain ⟨v, rfl, z⟩ := mem_cC.1 (w1 i (mem_supp.2 q)); obtain ⟨a, rfl⟩ := (H.z0 v).1 z; exact hi ⟨a, rfl⟩, zero_smul]
    · rw [← H.out]; rfl
  rw [s1, sum_chart]
  rcases (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => w0 (.inl (e a))).eq_or_lt with q | q
  · have z := all_zero (fun a => w0 (.inl (e a))) q.symm
    refine ⟨_, .inl rfl, ?_⟩
    have z' : ∀ a, w (.inl (e a)) = 0 := fun a => congrFun z a
    simp only [z', zero_smul, Finset.sum_const_zero, map_zero, add_zero]; exact PL.M6.Secant.cone_zero
  set S := ∑ a, w (.inl (e a)) with hS
  obtain ⟨ζ, z0, ⟨B, hB, sB⟩, ez⟩ := phi_surj H.body (∑ a, (S⁻¹ * w (.inl (e a))) • la • d a)
  have en : n (∑ a, w (.inl (e a)) • la • d a) = S • n (∑ a, ζ a • d a) := by
    rw [← phi_eq (d := d) ζ, ← ez, ← map_smul, Finset.smul_sum]; congr 1; exact Finset.sum_congr rfl fun a _ => by
      have q' := q.ne'
      simp only [smul_smul]; congr 1; field_simp
  rw [en, ← smul_add]
  set m := ∑ a, ζ a with hm
  have m1 : m ≤ la := by
    have e1 := h_eq H.body hB sB
    have : phi d 0 ζ = ∑ a, (S⁻¹ * w (.inl (e a))) • la • d a := by rw [ez, zero_add]
    rw [this, map_sum] at e1
    rw [hm, ← e1]
    have : ∀ a, h B ((S⁻¹ * w (.inl (e a))) • la • d a) ≤ (S⁻¹ * w (.inl (e a))) * la := fun a => by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; have := (H.fle B hB a).1
      exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (inv_pos.2 q).le (w0 _))
    refine (Finset.sum_le_sum fun a _ => this a).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hS, inv_mul_cancel₀ q.ne', one_mul]
  by_cases k : m ≤ 1
  · refine ⟨_, .inl rfl, ?_⟩
    have hz : (0 : Fin 3 → ℝ) + phi d 0 ζ ∈ convexHull ℝ (Set.range d) := (H.body.hull _).2 fun B' hB' => by
      rw [add_sub_cancel_left]; exact (h_le H.body hB' z0).trans k
    obtain ⟨v, v0, v1, ev⟩ := (hull_iff _).1 hz
    rw [← phi_eq, ev]
    have : S • (c + n (∑ a, v a • d a)) = ∑ a, (S * v a) • fP x π d c n (.inr a) := by
      simp only [mul_smul, ← Finset.smul_sum]; congr 1
      show _ = ∑ a, v a • (c + n (d a)); rw [sum_chart, v1, one_smul]
    rw [this]; exact sum_cone (fun a => mul_nonneg q.le (v0 a)) fun a _ => mem_cK.2 ⟨a, rfl⟩
  · push Not at k
    refine ⟨_, .inr ⟨B, hB, rfl⟩, ?_⟩
    have mp : 0 < m := by linarith
    have lp : 0 < la - 1 := by linarith
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = (m - 1) / (la - 1) := ⟨_, rfl⟩
    have μ0 : 0 ≤ μ := by rw [hμ]; exact div_nonneg (by linarith) lp.le
    have μ1 : μ ≤ 1 := by rw [hμ, div_le_one lp]; linarith
    have μe : μ * (la - 1) = m - 1 := by rw [hμ, div_mul_cancel₀ _ lp.ne']
    have co : (1 - μ) * m⁻¹ + μ * (la * m⁻¹) = 1 := by field_simp; linarith
    have s0 : ∑ a, ζ a / m = 1 := by rw [← Finset.sum_div, ← hm, div_self mp.ne']
    have t1 : ∑ a, (ζ a / m) • fP x π d c n (.inr a) = c + m⁻¹ • n (∑ a, ζ a • d a) := by
      show ∑ a, (ζ a / m) • (c + n (d a)) = _
      rw [sum_chart, s0, one_smul, ← map_smul, Finset.smul_sum]; simp only [smul_smul, div_eq_inv_mul]
    have t2 : ∑ a, (ζ a / m) • fP x π d c n (.inl (e a)) = c + (la * m⁻¹) • n (∑ a, ζ a • d a) := by
      have : ∀ a, fP x π d c n (.inl (e a)) = c + n (la • d a) := H.out
      simp only [this]
      rw [sum_chart, s0, one_smul, ← map_smul, Finset.smul_sum]; simp only [smul_smul]
      congr 2; exact Finset.sum_congr rfl fun a _ => by congr 1; field_simp
    have : S • (c + n (∑ a, ζ a • d a)) = ∑ a, (S * ((1 - μ) * (ζ a / m))) • fP x π d c n (.inr a) + ∑ a, (S * (μ * (ζ a / m))) • fP x π d c n (.inl (e a)) := by
      simp only [mul_smul S, ← Finset.smul_sum]; rw [← smul_add]; congr 1
      simp only [mul_smul, ← Finset.smul_sum]; rw [t1, t2]
      have : (1 - μ) • (c + m⁻¹ • n (∑ a, ζ a • d a)) + μ • (c + (la * m⁻¹) • n (∑ a, ζ a • d a)) = c + ((1 - μ) * m⁻¹ + μ * (la * m⁻¹)) • n (∑ a, ζ a • d a) := by module
      rw [this, co, one_smul]
    rw [this]
    have ne0 : ∀ {t : ℝ} a, S * (t * (ζ a / m)) ≠ 0 → a ∈ B := fun {t} a k => sB (mem_supp.2 fun z => k (by rw [z]; simp))
    refine PL.M6.Secant.cone_add (sum_cone (fun a => mul_nonneg q.le (mul_nonneg (by linarith) (div_nonneg (z0 a) mp.le))) fun a k => mem_cFr.2 ⟨a, ne0 a k, .inl rfl⟩)
      (sum_cone (fun a => mul_nonneg q.le (mul_nonneg μ0 (div_nonneg (z0 a) mp.le))) fun a k => mem_cFr.2 ⟨a, ne0 a k, .inr rfl⟩)

omit H in
theorem SF.self {N : Type} [Fintype N] {P : N → E4} (F : Set N) : SF P F F := ⟨subset_rfl, 0, fun v hv => ⟨le_rfl, fun _ => hv, fun _ => rfl⟩⟩

/-- **The filling covers the box.** Source: "This fills the box B_j(y) with the cell F'_j = c_j + r'D_j, with its collar, and with simplices." -/
theorem Shl.fill_cov [LinearOrder (W ⊕ U)] {y : E4} (hy : y ∈ cone (fP x π d c n) (cC Z U f1 : Set (W ⊕ U))) : ∃ s ∈ PulledPart (fP x π d c n) (kA e T) (dB Z U f0 f1), y ∈ cone (fP x π d c n) s := by
  obtain ⟨f, hf, h⟩ := H.fromBox hy
  by_cases q : f = f0
  · rw [q] at h
    obtain ⟨C, hC, h'⟩ := H.collar h; exact ⟨C, .inl ⟨C, hC, SF.self _⟩, h'⟩
  · obtain ⟨w, w0, p, e⟩ := ((pulling_cones H.cells).2.1 _ ⟨_, .inr ⟨f, q, hf, rfl⟩, sf_iff.2 (SF.self _)⟩ y).1 (coneOf_iff.2 h)
    exact ⟨supp w, .inr ⟨_, ⟨f, q, hf, rfl⟩, _, rfl, p⟩, by rw [e]; exact mem_cone_of w0 fun i hi => hi⟩

theorem Shl.fill_sub {s : Set (W ⊕ U)} {y : E4} (hy : y ∈ cone (fP x π d c n) s) : y ∈ cone (fP x π d c n) (cC Z U f1 : Set (W ⊕ U)) := cone_trans' (fun i _ => H.rayBox i) hy

theorem Shl.rep (m : E4 →ₗ[ℝ] ℝ) : ∃ q : EV 5, ∀ X, q ⬝ᵥ X = m (π X) := by
  refine ⟨fun i => m (π fun j => if i = j then 1 else 0), fun X => ?_⟩
  have := LinearMap.pi_apply_eq_sum_univ (m ∘ₗ π) X
  rw [LinearMap.comp_apply] at this
  rw [this]; exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]; rfl

/-- A 2-face of the box is in exactly one other facet of the slab. `m` is the form of the 2-face. -/
theorem Shl.ridge (dj : ∀ w, Z f1 w → ¬ Z f0 w) (m : E4 →ₗ[ℝ] ℝ) (m0 : ∀ w, Z f1 w → 0 ≤ m (π (x w))) (w1 : ∃ w, Z f1 w ∧ m (π (x w)) = 0) (w2 : ∃ w, Z f1 w ∧ m (π (x w)) ≠ 0)
    (mx : ∀ m' : E4 →ₗ[ℝ] ℝ, (∀ w, Z f1 w → m (π (x w)) = 0 → m' (π (x w)) = 0) → ∃ t : ℝ, ∀ w, Z f1 w → m' (π (x w)) = t * m (π (x w))) :
    ∃ f, f ≠ f0 ∧ f ≠ f1 ∧ ∀ w, Z f1 w → (Z f w ↔ m (π (x w)) = 0) := by
  obtain ⟨q, hq⟩ := H.rep m
  have qn : ∀ w, 0 ≤ q ⬝ᵥ x w := fun w => by
    rw [hq]
    refine cone_nn (fun v hv => ?_) (H.rayBox (.inl w))
    obtain ⟨w', rfl, z⟩ := mem_cC.1 hv; exact m0 w' z
  obtain ⟨b, b0, eq⟩ := pol_dual H.pol qn
  have eo : ∑ f, b f * (l f ⬝ᵥ o) = 0 := by
    have := hq o; rw [H.po, map_zero, eq, sum_dotProduct] at this
    simpa only [smul_dotProduct, smul_eq_mul] using this
  obtain ⟨f, hf, bf⟩ : ∃ f, f ≠ f1 ∧ b f ≠ 0 := by
    by_contra k; push Not at k
    rw [Finset.sum_eq_single f1 (fun f _ hf => by rw [k f hf, zero_mul]) fun k => absurd (Finset.mem_univ _) k] at eo
    have b1 := (mul_eq_zero.1 eo).resolve_right H.dn.ne
    have : q = 0 := by rw [eq]; refine Finset.sum_eq_zero fun f _ => ?_; by_cases z : f = f1; exacts [by rw [z, b1, zero_smul], by rw [k f z, zero_smul]]
    obtain ⟨w, -, hw⟩ := w2
    exact hw (by rw [← hq, this, zero_dotProduct])
  have on : ∀ w, m (π (x w)) = 0 → Z f w := fun w hw => by
    rw [← hq, eq, sum_dotProduct] at hw
    have := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => by rw [smul_dotProduct, smul_eq_mul]; exact mul_nonneg (b0 f) (H.pol.nn f w)).1 hw f (Finset.mem_univ f)
    rw [smul_dotProduct, smul_eq_mul] at this
    exact (H.tab f w).1 ((mul_eq_zero.1 this).resolve_left bf)
  obtain ⟨ψ, hψ⟩ := H.ds (l f - ((l f ⬝ᵥ o) * (l f1 ⬝ᵥ o)⁻¹) • l f1) (by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, inv_mul_cancel_right₀ H.dn.ne, sub_self])
  have ev : ∀ w, Z f1 w → ψ (π (x w)) = l f ⬝ᵥ x w := fun w hw => by rw [hψ, sub_dotProduct, smul_dotProduct, (H.tab f1 w).2 hw, smul_zero, sub_zero]
  obtain ⟨t, ht⟩ := mx ψ fun w hw z => by rw [ev w hw]; exact (H.tab f w).2 (on w z)
  have t0 : t ≠ 0 := fun z => by
    obtain ⟨r, hr⟩ := H.pol.kf f1 (l f) fun w hw => by rw [← ev w ((H.tab _ _).1 hw), ht w ((H.tab _ _).1 hw), z, zero_mul]
    exact hf (H.pol.jf f1 f r hr)
  refine ⟨f, fun k => ?_, hf, fun w hw => ⟨fun k => ?_, on w⟩⟩
  · obtain ⟨w, a, b⟩ := w1; exact dj w a (k ▸ on w b)
  · have := ht w hw; rw [ev w hw, (H.tab f w).2 k] at this
    exact (mul_eq_zero.1 this.symm).resolve_left t0

/-- the faces of a cell of the projected slab are given by the table -/
theorem Shl.tC {f : Φ} (hf : f ≠ f1) (G : Set (W ⊕ U)) : SF (fP x π d c n) (cC Z U f : Set (W ⊕ U)) G ↔ G ⊆ cC Z U f ∧ ∃ Γ : Set Φ, ∀ w, Z f w → ((.inl w : W ⊕ U) ∈ G ↔ ∀ g ∈ Γ, Z g w) := by
  constructor
  · rintro ⟨s, m, hm⟩
    obtain ⟨q, hq⟩ := H.rep m
    have t0 : ∀ w, 0 ≤ |q ⬝ᵥ x w| / (l f ⬝ᵥ x w) := fun w => div_nonneg (abs_nonneg _) (H.pol.nn f w)
    obtain ⟨M, hM⟩ : ∃ M, M = ∑ w, |q ⬝ᵥ x w| / (l f ⬝ᵥ x w) := ⟨_, rfl⟩
    have hv : ∀ w, Z f w → 0 ≤ m (π (x w)) ∧ (m (π (x w)) = 0 ↔ (.inl w : W ⊕ U) ∈ G) := fun w hw => hm (.inl w) (mem_cC.2 ⟨w, rfl, hw⟩)
    have qn : ∀ w, 0 ≤ (q + M • l f) ⬝ᵥ x w := fun w => by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rcases (H.pol.nn f w).eq_or_lt with k | k
      · rw [← k, mul_zero, add_zero, hq]; exact (hv w ((H.tab f w).1 k.symm)).1
      · have := Finset.single_le_sum (f := fun w => |q ⬝ᵥ x w| / (l f ⬝ᵥ x w)) (fun w _ => t0 w) (Finset.mem_univ w)
        have : |q ⬝ᵥ x w| / (l f ⬝ᵥ x w) ≤ M := by rw [hM]; exact this
        rw [div_le_iff₀ k] at this
        have := neg_abs_le (q ⬝ᵥ x w); linarith
    obtain ⟨b, b0, eq⟩ := pol_dual H.pol qn
    refine ⟨s, {g | b g ≠ 0}, fun w hw => ?_⟩
    have e1 : m (π (x w)) = ∑ g, b g * (l g ⬝ᵥ x w) := by
      have : (q + M • l f) ⬝ᵥ x w = m (π (x w)) := by rw [add_dotProduct, smul_dotProduct, (H.tab f w).2 hw, smul_zero, add_zero, hq]
      rw [← this, eq, sum_dotProduct]; simp only [smul_dotProduct, smul_eq_mul]
    rw [← (hv w hw).2, e1, Finset.sum_eq_zero_iff_of_nonneg fun g _ => mul_nonneg (b0 g) (H.pol.nn g w)]
    exact ⟨fun k g hg => (H.tab g w).1 ((mul_eq_zero.1 (k g (Finset.mem_univ g))).resolve_left hg), fun k g _ => by
      by_cases z : b g = 0
      · rw [z, zero_mul]
      · rw [(H.tab g w).2 (k g z), mul_zero]⟩
  · rintro ⟨s, Γ, hΓ⟩
    let k0 : EV 5 := ∑ g, if g ∈ Γ then l g else 0
    obtain ⟨ψ, hψ⟩ := H.ds (k0 - ((k0 ⬝ᵥ o) * (l f ⬝ᵥ o)⁻¹) • l f) (by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, inv_mul_cancel_right₀ (H.up f hf).ne', sub_self])
    refine ⟨s, ψ, fun v hv => ?_⟩
    obtain ⟨w, rfl, z⟩ := mem_cC.1 hv
    have ev : ψ (fP x π d c n (.inl w)) = ∑ g, (if g ∈ Γ then l g else 0) ⬝ᵥ x w := by
      show ψ (π (x w)) = _
      rw [hψ, sub_dotProduct, smul_dotProduct, (H.tab f w).2 z, smul_zero, sub_zero, sum_dotProduct]
    have nn : ∀ g ∈ Finset.univ, 0 ≤ (if g ∈ Γ then l g else 0) ⬝ᵥ x w := fun g _ => by
      split_ifs; exacts [H.pol.nn g w, by rw [zero_dotProduct]]
    rw [ev]; refine ⟨Finset.sum_nonneg nn, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg nn, hΓ w z]
    refine ⟨fun k g hg => ?_, fun k g _ => ?_⟩
    · have := k g (Finset.mem_univ g); rw [ite_eq_left hg] at this; exact (H.tab g w).1 this
    · by_cases hg : g ∈ Γ
      · rw [ite_eq_left hg]; exact (H.tab g w).2 (k g hg)
      · rw [ite_eq_right hg, zero_dotProduct]

/-- the faces of the body are given by its triangles -/
theorem Shl.tK (G : Set (W ⊕ U)) : SF (fP x π d c n) (cK W U : Set (W ⊕ U)) G ↔ G = (cK W U : Set (W ⊕ U)) ∨ ∃ B ∈ T, ∃ A ⊆ B, G = {i | ∃ a ∈ A, i = .inr a} := by
  let _ : LinearOrder U := LinearOrder.lift' (Fintype.equivFin U) (Equiv.injective _)
  constructor
  · rintro ⟨s, m, hm⟩
    have hv : ∀ a, 0 ≤ m c + (m ∘ₗ n) (d a) ∧ (m c + (m ∘ₗ n) (d a) = 0 ↔ (.inr a : W ⊕ U) ∈ G) := fun a => by
      have := hm (.inr a) (mem_cK.2 ⟨a, rfl⟩)
      have e : m (fP x π d c n (.inr a)) = m c + (m ∘ₗ n) (d a) := map_add m c (n (d a))
      rwa [e] at this
    let A : Finset U := Finset.univ.filter fun a => (.inr a : W ⊕ U) ∈ G
    have hA : ∀ a, a ∈ A ↔ (.inr a : W ⊕ U) ∈ G := fun a => by simp [A]
    have eG : G = {i | ∃ a ∈ A, i = .inr a} := by
      ext i; constructor
      · intro hi; obtain ⟨a, rfl⟩ := mem_cK.1 (s hi); exact ⟨a, (hA a).2 hi, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact (hA a).1 ha
    by_cases q : A = Finset.univ
    · left; rw [eG, q]; ext i; simp [cK]
    · obtain ⟨B, hB, sB⟩ := face_tri H.body (m c) (m ∘ₗ n) (fun a => (hv a).1) (fun a => (hA a).trans (hv a).2.symm) q
      exact .inr ⟨B, hB, A, sB, eG⟩
  · rintro (rfl | ⟨B, hB, A, sA, rfl⟩)
    · exact SF.self _
    · exact (H.kI hB).trans (H.sIn hB fun i ⟨a, ha, q⟩ => ⟨a, sA ha, q⟩)

/-- the faces of a frustum of the collar -/
theorem Shl.tF {B : Finset U} (hB : B ∈ T) (G : Set (W ⊕ U)) : SF (fP x π d c n) (cFr e B : Set (W ⊕ U)) G ↔ ∃ A ⊆ B, G = {i | ∃ a ∈ A, i = .inr a} ∨ G = {i | ∃ a ∈ A, i = .inl (e a)} ∨ G = (cFr e A : Set (W ⊕ U)) := by
  have l1 := H.la1
  constructor
  · rintro ⟨s, m, hm⟩
    have hi : ∀ a ∈ B, 0 ≤ m c + m (n (d a)) ∧ (m c + m (n (d a)) = 0 ↔ (.inr a : W ⊕ U) ∈ G) := fun a ha => by
      have := hm (.inr a) (mem_cFr.2 ⟨a, ha, .inl rfl⟩)
      have e : m (fP x π d c n (.inr a)) = m c + m (n (d a)) := map_add m c (n (d a))
      rwa [e] at this
    have ho : ∀ a ∈ B, 0 ≤ m c + la * m (n (d a)) ∧ (m c + la * m (n (d a)) = 0 ↔ (.inl (e a) : W ⊕ U) ∈ G) := fun a ha => by
      have := hm (.inl (e a)) (mem_cFr.2 ⟨a, ha, .inr rfl⟩)
      have e : m (fP x π d c n (.inl (e a))) = m c + la * m (n (d a)) := by show m (π (x (e a))) = _; rw [H.out, map_add, map_smul, map_smul, smul_eq_mul]
      rwa [e] at this
    by_cases k1 : ∃ a ∈ B, (.inr a : W ⊕ U) ∈ G
    · by_cases k2 : ∃ a ∈ B, (.inl (e a) : W ⊕ U) ∈ G
      · obtain ⟨a, ha, ka⟩ := k1
        obtain ⟨b, hb, kb⟩ := k2
        have a1 := (hi a ha).2.2 ka; have a2 := (ho a ha).1
        have b1 := (ho b hb).2.2 kb; have b2 := (hi b hb).1
        have c0 : m c = 0 := by
          apply le_antisymm
          · have : m c * (la - 1) ≤ 0 := by nlinarith
            by_contra q; push Not at q; nlinarith [mul_pos q (sub_pos.2 l1)]
          · have : 0 ≤ (la - 1) * m c := by nlinarith
            by_contra q; push Not at q; nlinarith [mul_pos (neg_pos.2 q) (sub_pos.2 l1)]
        refine ⟨B.filter fun a => (.inr a : W ⊕ U) ∈ G, Finset.filter_subset _ _, .inr (.inr ?_)⟩
        have same : ∀ a ∈ B, ((.inr a : W ⊕ U) ∈ G ↔ (.inl (e a) : W ⊕ U) ∈ G) := fun a ha => by
          rw [← (hi a ha).2, ← (ho a ha).2, c0, zero_add, zero_add, mul_eq_zero, or_iff_right (by linarith : la ≠ 0)]
        ext i; rw [mem_cFr]; constructor
        · intro h'
          obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 (s h')
          · exact ⟨u, Finset.mem_filter.2 ⟨hu, h'⟩, .inl rfl⟩
          · exact ⟨u, Finset.mem_filter.2 ⟨hu, (same u hu).2 h'⟩, .inr rfl⟩
        · rintro ⟨u, hu, rfl | rfl⟩
          · exact (Finset.mem_filter.1 hu).2
          · exact (same u (Finset.mem_filter.1 hu).1).1 (Finset.mem_filter.1 hu).2
      · push Not at k2
        refine ⟨B.filter fun a => (.inr a : W ⊕ U) ∈ G, Finset.filter_subset _ _, .inl ?_⟩
        ext i; constructor
        · intro h'
          obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 (s h')
          exacts [⟨u, Finset.mem_filter.2 ⟨hu, h'⟩, rfl⟩, absurd h' (k2 u hu)]
        · rintro ⟨u, hu, rfl⟩; exact (Finset.mem_filter.1 hu).2
    · push Not at k1
      refine ⟨B.filter fun a => (.inl (e a) : W ⊕ U) ∈ G, Finset.filter_subset _ _, .inr (.inl ?_)⟩
      ext i; constructor
      · intro h'
        obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 (s h')
        exacts [absurd h' (k1 u hu), ⟨u, Finset.mem_filter.2 ⟨hu, h'⟩, rfl⟩]
      · rintro ⟨u, hu, rfl⟩; exact (Finset.mem_filter.1 hu).2
  · rintro ⟨A, sA, rfl | rfl | rfl⟩
    · exact (H.frI hB).trans (H.sIn hB fun i ⟨a, ha, q⟩ => ⟨a, sA ha, q⟩)
    · exact (H.frO hB).trans (H.sOut hB fun i ⟨a, ha, q⟩ => ⟨a, sA ha, q⟩)
    · have li : LinearIndependent ℝ fun a : (B : Set U) => n (d a) := by
        refine Fintype.linearIndependent_iff.2 fun w hw a => ?_
        have hw : ∑ i : (B : Set U), w i • d i = 0 := H.ni (by rw [map_zero, map_sum, ← hw]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
        have s0 : ∑ i, w i = 0 := by
          have := congrArg (h B) hw
          rw [map_sum, map_zero] at this; rw [← this]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, (H.fle B hB i).2.2 i.2, mul_one]
        exact affineIndependent_iff.1 (H.body.tri B hB) Finset.univ w s0 hw a (Finset.mem_univ _)
      obtain ⟨-, θ, hθ⟩ := li_face (P := fun a : U => n (d a)) (σ := (B : Set U)) li (τ := (A : Set U)) (Finset.coe_subset.2 sA)
      refine ⟨fun i hi => by obtain ⟨a, ha, q⟩ := mem_cFr.1 hi; exact mem_cFr.2 ⟨a, sA ha, q⟩, θ - θ c • g, fun v hv => ?_⟩
      have im : ∀ {u : U}, ((.inr u : W ⊕ U) ∈ (cFr e A : Set (W ⊕ U)) ↔ u ∈ A) ∧ ((.inl (e u) : W ⊕ U) ∈ (cFr e A : Set (W ⊕ U)) ↔ u ∈ A) := fun {u} => by
        rw [mem_cFr, mem_cFr]
        refine ⟨⟨?_, fun k => ⟨u, k, .inl rfl⟩⟩, ⟨?_, fun k => ⟨u, k, .inr rfl⟩⟩⟩
        · rintro ⟨u', hu', q | q⟩
          · obtain rfl := Sum.inr.inj q; exact hu'
          · cases q
        · rintro ⟨u', hu', q | q⟩
          · cases q
          · obtain rfl := H.inj (Sum.inl.inj q); exact hu'
      obtain ⟨u, hu, rfl | rfl⟩ := mem_cFr.1 hv
      · have : (θ - θ c • g) (fP x π d c n (.inr u)) = θ (n (d u)) := by
          show (θ - θ c • g) (c + n (d u)) = _; simp [H.gc, H.gn]
        rw [this, im.1]; exact hθ u hu
      · have : (θ - θ c • g) (fP x π d c n (.inl (e u))) = la * θ (n (d u)) := by
          show (θ - θ c • g) (π (x (e u))) = _; rw [H.out]; simp [H.gc, H.gn]
        have lp : 0 < la := by linarith
        rw [this, im.2, mul_eq_zero, or_iff_right lp.ne']; exact ⟨mul_nonneg lp.le (hθ u hu).1, (hθ u hu).2⟩

/-- **The filling has one table**: it depends only on the table of the slab, the triangles of the body and the order. -/
theorem Shl.table [LinearOrder (W ⊕ U)] {x' : W → EV 5} {l' : Φ → EV 5} {o' : EV 5} {π' : EV 5 →ₗ[ℝ] E4} {h' : Finset U → (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {d' : U → Fin 3 → ℝ} {c' : E4} {g' : E4 →ₗ[ℝ] ℝ} {n' : (Fin 3 → ℝ) →ₗ[ℝ] E4} {la' : ℝ}
    (H' : Shl x' l' Z f0 f1 e o' π' T h' d' c' g' n' la') : PulledPart (fP x π d c n) (kA e T) (dB Z U f0 f1) = PulledPart (fP x' π' d' c' n') (kA e T) (dB Z U f0 f1) := by
  have sA : ∀ C ∈ kA e T, ∀ G : Set (W ⊕ U), SF (fP x π d c n) (C : Set (W ⊕ U)) G ↔ SF (fP x' π' d' c' n') (C : Set (W ⊕ U)) G := by
    rintro C (rfl | ⟨B, hB, rfl⟩) G
    · rw [H.tK, H'.tK]
    · rw [H.tF hB, H'.tF hB]
  have sB : ∀ C ∈ dB Z U f0 f1, ∀ G : Set (W ⊕ U), SF (fP x π d c n) (C : Set (W ⊕ U)) G ↔ SF (fP x' π' d' c' n') (C : Set (W ⊕ U)) G := by
    rintro C ⟨f, hf, hf', rfl⟩ G
    rw [H.tC hf', H'.tC hf']
  have fc : Faces (fP x π d c n) (kA e T ∪ dB Z U f0 f1) = Faces (fP x' π' d' c' n') (kA e T ∪ dB Z U f0 f1) := by
    ext G
    refine exists_congr fun C => and_congr_right fun hC => ?_
    rw [sf_iff, sf_iff]; exact hC.elim (fun k => sA C k G) fun k => sB C k G
  unfold PulledPart
  rw [fc]
  congr 1
  ext G; exact exists_congr fun C => and_congr_right fun hC => sA C hC G

end shells3

/-! ### One box over the space `S` -/

section body2

variable {U Φ : Type} [Fintype U] [Fintype Φ] {p : U → EV 4} {m : Φ → EV 4} {Z : Φ → U → Prop}

theorem pv_on (P : Pol p m) (tb : ∀ A v, m A ⬝ᵥ p v = 0 ↔ Z A v) (tri : ∀ A, {v | Z A v}.ncard = 3) (v : U) : ∃ A, Z A v := by
  by_contra q; push Not at q
  obtain ⟨A⟩ : Nonempty Φ := pol_neF (by norm_num) P
  obtain ⟨v', h⟩ : ∃ v', v' ≠ v := by
    by_contra k; push Not at k
    have : {v | Z A v}.ncard ≤ ({v} : Set U).ncard := Set.ncard_le_ncard (fun u _ => k u) (Set.finite_singleton v)
    rw [tri A, Set.ncard_singleton] at this; omega
  obtain ⟨t, ht⟩ := P.kv v (p v') fun A hA => absurd ((tb _ _).1 hA) (q A)
  exact h (P.iv v v' t ht)

theorem pv_li (P : Pol p m) (tb : ∀ A v, m A ⬝ᵥ p v = 0 ↔ Z A v) (tri : ∀ A, {v | Z A v}.ncard = 3) (A : Φ) : LinearIndependent ℝ fun v : {v // m A ⬝ᵥ p v = 0} => p v.1 := by
  have ca : Fintype.card {v // m A ⬝ᵥ p v = 0} = 3 := by
    rw [← tri A, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => tb A v)
  let L : EV 4 →ₗ[ℝ] ({v // m A ⬝ᵥ p v = 0} → ℝ) := LinearMap.pi fun v => dotL (p v.1)
  have k : LinearMap.ker L ≤ Submodule.span ℝ {m A} := fun y hy => by
    obtain ⟨t, ht⟩ := P.kf A y fun v hv => by
      have := congrFun (LinearMap.mem_ker.1 hy) ⟨v, hv⟩; rw [dotProduct_comm]; exact this
    rw [ht]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have k1 : finrank ℝ (LinearMap.ker L) ≤ 1 := (Submodule.finrank_mono k).trans ((finrank_span_le_card ({m A} : Set (EV 4))).trans (by simp))
  have r := LinearMap.finrank_range_add_finrank_ker L
  have r4 : finrank ℝ (EV 4) = 4 := by simp
  have r3 : finrank ℝ ({v // m A ⬝ᵥ p v = 0} → ℝ) = 3 := by rw [Module.finrank_fintype_fun_eq_card, ca]
  have s : LinearMap.range L = ⊤ := Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le (LinearMap.range L); omega)
  refine Fintype.linearIndependent_iff.2 fun w hw i => ?_
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 s (Pi.single i 1)
  have e : ∑ v, w v * (p v.1 ⬝ᵥ y) = 0 := by
    have := congrArg (· ⬝ᵥ y) hw; simpa [sum_dotProduct, smul_dotProduct] using this
  have e' : ∀ v, p v.1 ⬝ᵥ y = (Pi.single i 1 : {v // m A ⬝ᵥ p v = 0} → ℝ) v := fun v => congrFun hy v
  simp only [e'] at e
  simpa [Pi.single_apply] using e

/-- an inner point is a combination of the vertices with positive coefficients -/
theorem pos_comb (P : Pol p m) {c : EV 4} (inn : ∀ A, 0 < m A ⬝ᵥ c) : ∃ b : U → ℝ, (∀ v, 0 < b v) ∧ c = ∑ v, b v • p v := by
  obtain ⟨Mx, hM⟩ : ∃ Mx, Mx = ∑ A, (m A ⬝ᵥ ∑ v, p v) / (m A ⬝ᵥ c) + 1 := ⟨_, rfl⟩
  have s0 : ∀ A, 0 ≤ m A ⬝ᵥ ∑ v, p v := fun A => by rw [dotProduct_sum]; exact Finset.sum_nonneg fun v _ => P.nn A v
  have t0 : ∀ A, 0 ≤ (m A ⬝ᵥ ∑ v, p v) / (m A ⬝ᵥ c) := fun A => div_nonneg (s0 A) (inn A).le
  have M0 : 0 < Mx := by rw [hM]; have := Finset.sum_nonneg fun A (_ : A ∈ Finset.univ) => t0 A; linarith
  obtain ⟨b, b0, hb⟩ := P.comp (c - Mx⁻¹ • ∑ v, p v) fun A => by
    have : (m A ⬝ᵥ ∑ v, p v) / (m A ⬝ᵥ c) ≤ Mx := by
      have : (m A ⬝ᵥ ∑ v, p v) / (m A ⬝ᵥ c) ≤ ∑ A, (m A ⬝ᵥ ∑ v, p v) / (m A ⬝ᵥ c) := Finset.single_le_sum (f := fun A => (m A ⬝ᵥ ∑ v, p v) / (m A ⬝ᵥ c)) (fun A _ => t0 A) (Finset.mem_univ A)
      rw [hM]; linarith
    rw [div_le_iff₀ (inn A)] at this
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, inv_mul_le_iff₀ M0]; exact this
  refine ⟨fun v => b v + Mx⁻¹, fun v => add_pos_of_nonneg_of_pos (b0 v) (inv_pos.2 M0), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; rw [← hb, sub_add_cancel]

end body2

/-- the vectors of `ℝ⁴` as points of the space with the norm -/
noncomputable def tE : EV 4 →ₗ[ℝ] E4 := (WithLp.linearEquiv 2 ℝ (EV 4)).symm.toLinearMap
theorem tE_apply (v : EV 4) : tE v = WithLp.toLp 2 v := rfl
/-- the form of a vector -/
noncomputable def fE (u : EV 4) : E4 →ₗ[ℝ] ℝ := dotL u ∘ₗ (WithLp.linearEquiv 2 ℝ (EV 4)).toLinearMap
theorem fE_apply (u v : EV 4) : fE u (tE v) = u ⬝ᵥ v := rfl

/-- the homothety with the centre `c` and the factor `ρ` in the hyperplane `φ = 1`, as a linear map -/
noncomputable def homL (φ c : EV 4) (ρ : ℝ) : EV 4 →ₗ[ℝ] EV 4 := ρ • LinearMap.id + (1 - ρ) • (dotL φ).smulRight c
theorem homL_apply (φ c : EV 4) (ρ : ℝ) (z : EV 4) : homL φ c ρ z = ρ • z + ((1 - ρ) * (φ ⬝ᵥ z)) • c := by
  show ρ • z + (1 - ρ) • ((φ ⬝ᵥ z) • c) = _; rw [smul_smul]
theorem homL_phi {φ c : EV 4} (oc : φ ⬝ᵥ c = 1) (ρ : ℝ) (z : EV 4) : φ ⬝ᵥ homL φ c ρ z = φ ⬝ᵥ z := by
  rw [homL_apply, dotProduct_add, dotProduct_smul, dotProduct_smul, oc]; simp only [smul_eq_mul]; ring
theorem homL_inv {φ c : EV 4} (oc : φ ⬝ᵥ c = 1) {ρ σ' : ℝ} (e : ρ * σ' = 1) (z : EV 4) : homL φ c ρ (homL φ c σ' z) = z := by
  rw [homL_apply, homL_phi oc, homL_apply, smul_add, smul_smul, smul_smul, e, one_smul, add_assoc, ← add_smul]
  rw [show ρ * ((1 - σ') * (φ ⬝ᵥ z)) + (1 - ρ) * (φ ⬝ᵥ z) = (1 - ρ * σ') * (φ ⬝ᵥ z) by ring, e, sub_self, zero_mul, zero_smul, add_zero]
theorem homL_one {φ c : EV 4} (ρ : ℝ) {z : EV 4} (h : φ ⬝ᵥ z = 1) : homL φ c ρ z = c + ρ • (z - c) := by
  rw [homL_apply, h, mul_one, smul_sub, sub_smul, one_smul]; abel

/-- the projection along `(1, κ c)`, followed by the homothety with the factor `ρ` -/
noncomputable def prS (φ c : EV 4) (ρ κ : ℝ) : EV 5 →ₗ[ℝ] E4 := tE ∘ₗ homL φ c ρ ∘ₗ (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin 4 → Fin 5) - (κ • LinearMap.proj (0 : Fin 5) : EV 5 →ₗ[ℝ] ℝ).smulRight c)
theorem prS_apply (φ c : EV 4) (ρ κ : ℝ) (X : EV 5) : prS φ c ρ κ X = tE (homL φ c ρ (Fin.tail X - (κ * X 0) • c)) := rfl
theorem prS_up (φ c : EV 4) (ρ κ τ : ℝ) (v : EV 4) : prS φ c ρ κ (up τ v) = tE (homL φ c ρ (v - (κ * τ) • c)) := by rw [prS_apply, up_tail, up_zero]

/-- the columns of the frame -/
noncomputable def colN (A : M4) : (Fin 3 → ℝ) →ₗ[ℝ] EV 4 where
  toFun z := A *ᵥ PT4.Jl.up 0 z
  map_add' z z' := by rw [← mulVec_add, up_add, add_zero]
  map_smul' t z := by rw [RingHom.id_apply, ← mulVec_smul, up_smul, mul_zero]

section colN
variable {A : M4} {φ c : EV 4} (A0 : A.det ≠ 0) (c0 : c = fun i => A i 0) (oc : φ ⬝ᵥ c = 1) (ck : ∀ k : Fin 3, φ ⬝ᵥ (fun i => A i k.succ) = 0)
include A0
theorem colN_inj : Function.Injective (colN A) := fun z z' h => (up_inj (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 A0.isUnit) h)).2
include c0 oc ck
theorem phi_A (w : EV 4) : φ ⬝ᵥ (A *ᵥ w) = w 0 := by
  have : φ ᵥ* A = Pi.single 0 1 := by
    funext k; refine Fin.cases ?_ (fun k => ?_) k
    · show φ ⬝ᵥ (fun i => A i 0) = _; rw [← c0, oc]; simp
    · show φ ⬝ᵥ (fun i => A i k.succ) = _; rw [ck k]; simp
  rw [dotProduct_mulVec, this, single_dotProduct, one_mul]
theorem colN_ker (x : EV 4) : φ ⬝ᵥ x = 0 ↔ ∃ z, colN A z = x := by
  constructor
  · intro h
    have q : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv _ A0.isUnit, one_mulVec]
    refine ⟨Fin.tail (A⁻¹ *ᵥ x), ?_⟩
    have z : (A⁻¹ *ᵥ x) 0 = 0 := by have := phi_A A0 c0 oc ck (A⁻¹ *ᵥ x); rw [q, h] at this; exact this.symm
    have k : PT4.Jl.up 0 (Fin.tail (A⁻¹ *ᵥ x)) = A⁻¹ *ᵥ x := by
      conv_rhs => rw [← up_eta (A⁻¹ *ᵥ x), z]
    show A *ᵥ PT4.Jl.up 0 _ = x
    rw [k, q]
  · rintro ⟨z, rfl⟩
    show φ ⬝ᵥ (A *ᵥ PT4.Jl.up 0 z) = 0
    rw [phi_A A0 c0 oc ck, up_zero]
theorem colN_tail {x : EV 4} (h : φ ⬝ᵥ x = 0) : colN A (Fin.tail (A⁻¹ *ᵥ x)) = x := by
  obtain ⟨z, rfl⟩ := (colN_ker A0 c0 oc ck x).1 h
  show colN A (Fin.tail (A⁻¹ *ᵥ (A *ᵥ PT4.Jl.up 0 z))) = _
  rw [mulVec_mulVec, nonsing_inv_mul _ A0.isUnit, one_mulVec, up_tail]
end colN

/-- **The slab from `2D_j` to `N_jB`, scaled, with the frustum from `D_j` to `2D_j`, projected**: the conditions `Shl` hold, if the constant `s` is large (`gr`, the printed condition (eq:grow)). Here `ρ = r/s` is the last scaling. -/
theorem shl_of {U Φ W Φ' : Type} [Fintype U] [Fintype Φ] [Fintype W] [Fintype Φ'] {p : U → EV 4} {m : Φ → EV 4} {Z : Φ → U → Prop} (Pb : Pol p m) (tb : ∀ A v, m A ⬝ᵥ p v = 0 ↔ Z A v) (tri : ∀ A, {v | Z A v}.ncard = 3)
    {φ c : EV 4} (one : ∀ v, φ ⬝ᵥ p v = 1) (oc : φ ⬝ᵥ c = 1) (inn : ∀ A, 0 < m A ⬝ᵥ c) {A : M4} (A0 : A.det ≠ 0) (c0 : c = fun i => A i 0) (ck : ∀ k : Fin 3, φ ⬝ᵥ (fun i => A i k.succ) = 0)
    {x : W → EV 5} {l : Φ' → EV 5} {Zs : Φ' → W → Prop} {e : U → W} {f0 f1 : Φ'} (Ps : Pol x l) (ts : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Zs f w) (x0 : ∀ v, x (e v) = up 0 (c + (2 : ℝ) • (p v - c))) (l0 : l f0 = up 1 0) (l1 : l f1 = up (-1) φ)
    (z0 : ∀ w, Zs f0 w ↔ ∃ v, w = e v) (n1 : ∀ v, ¬ Zs f1 (e v)) (ne : f0 ≠ f1) (i0 : Function.Injective e) {s ρ : ℝ} (s1 : 1 < s) (ρ0 : 0 < ρ) (gr : ∀ f, f ≠ f0 → f ≠ f1 → 0 < l f ⬝ᵥ up 1 0 + (s - 1) * (l f ⬝ᵥ up 1 c)) :
    Shl (fun w => (if Zs f1 w then s else 1) • x w) l Zs f0 f1 e (up s ((s - 1) • c)) (prS φ c ρ ((s - 1) / s)) (Tri Z) (fun B => ρ⁻¹ • triForm m Z c (colN A) B) (fun v => ρ • Fin.tail (A⁻¹ *ᵥ (p v - c))) (tE c) (fE φ) (tE ∘ₗ colN A) 2 := by
  have sp : 0 < s := by linarith
  have k0 : ∀ w, 0 < (if Zs f1 w then s else 1) := fun w => by split_ifs; exacts [sp, one_pos]
  have dN : ∀ v, colN A (Fin.tail (A⁻¹ *ᵥ (p v - c))) = p v - c := fun v => colN_tail A0 c0 oc ck (by rw [dotProduct_sub, one, oc, sub_self])
  have ph2 : ∀ v, φ ⬝ᵥ (c + (2 : ℝ) • (p v - c)) = 1 := fun v => by rw [dotProduct_add, dotProduct_smul, dotProduct_sub, one, oc, sub_self, smul_zero, add_zero]
  have : Nonempty Φ := pol_neF (by norm_num) Pb
  refine ⟨?_, fun f w => ?_, fun f hf => ?_, ?_, ?_, fun k hk => ?_, z0, ne, i0, ?_, ?_, ?_, fun x => ?_, one_lt_two, fun a => ?_, ?_⟩
  · have := pol_scale Ps (a := fun _ => 1) k0 fun _ => one_pos
    simpa only [one_smul] using this
  · rw [dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right (k0 w).ne', ts]
  · by_cases q : f = f0
    · rw [q, l0, up_dot, zero_dotProduct, add_zero, one_mul]; exact sp
    · have : l f ⬝ᵥ up s ((s - 1) • c) = l f ⬝ᵥ up 1 0 + (s - 1) * (l f ⬝ᵥ up 1 c) := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add, up_smul, up_add, zero_add]; congr 2; ring
      rw [this]; exact gr f q hf
  · rw [l1, up_dot, dotProduct_smul, oc, smul_eq_mul]; linarith
  · rw [prS_up, div_mul_cancel₀ _ sp.ne', sub_self, map_zero, map_zero]
  · refine ⟨fE (Fin.tail k) ∘ₗ tE ∘ₗ homL φ c ρ⁻¹ ∘ₗ (WithLp.linearEquiv 2 ℝ (EV 4)).toLinearMap, fun X => ?_⟩
    show Fin.tail k ⬝ᵥ homL φ c ρ⁻¹ (homL φ c ρ (Fin.tail X - ((s - 1) / s * X 0) • c)) = _
    rw [homL_inv oc (inv_mul_cancel₀ ρ0.ne'), dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e1 : k ⬝ᵥ X = k 0 * X 0 + Fin.tail k ⬝ᵥ Fin.tail X := by conv_lhs => rw [← up_eta k, ← up_eta X, up_dot]
    have e2 : k 0 * s + (s - 1) * (Fin.tail k ⬝ᵥ c) = 0 := by rw [← hk]; conv_rhs => rw [← up_eta k, up_dot, dotProduct_smul, smul_eq_mul]
    rw [e1]
    have : k 0 = -((s - 1) / s * (Fin.tail k ⬝ᵥ c)) := by field_simp; linarith
    rw [this]; ring
  · exact (body_of Pb tb tri (pv_on Pb tb tri) (pv_li Pb tb tri) one oc inn (colN_inj A0) (colN_ker A0 c0 oc ck) fun v => by rw [dN]; abel).smul ρ0
  · exact (WithLp.linearEquiv 2 ℝ (EV 4)).symm.injective.comp (colN_inj A0)
  · rw [fE_apply]; exact oc
  · have : fE φ x = φ ⬝ᵥ x.ofLp := rfl
    rw [this, colN_ker A0 c0 oc ck]
    exact exists_congr fun z => ⟨fun h => by show tE (colN A z) = x; rw [h]; rfl, fun h => by rw [← h]; rfl⟩
  · show prS φ c ρ _ ((if Zs f1 (e a) then s else 1) • x (e a)) = _
    rw [ite_eq_right (n1 a), one_smul, x0, prS_up, mul_zero, zero_smul, sub_zero, homL_one ρ (ph2 a), add_sub_cancel_left]
    show _ = tE c + tE (colN A ((2 : ℝ) • ρ • Fin.tail (A⁻¹ *ᵥ (p a - c))))
    simp only [map_add, map_smul, dN]; rw [smul_comm]
  · refine ⟨up 0 c, ?_, ?_, fun f => ?_, fun f hf hf' => ?_⟩
    · rw [prS_up, mul_zero, zero_smul, sub_zero, homL_one ρ oc, sub_self, smul_zero, add_zero]
    · rw [l0, up_dot, zero_dotProduct, mul_zero, add_zero]
    all_goals
      obtain ⟨b, b0, hb⟩ := pos_comb Pb inn
      have b1 : ∑ v, b v = 1 := by
        have := congrArg (φ ⬝ᵥ ·) hb
        simp only [dotProduct_sum, dotProduct_smul, one, oc, smul_eq_mul, mul_one] at this
        exact this.symm
      have hb' : up 0 c = ∑ v, b v • x (e v) := by
        simp only [x0, up_smul, mul_zero]
        have q1 : ∑ v, b v • (c + (2 : ℝ) • (p v - c)) = c := by
          simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, b1, one_smul, smul_comm _ (2 : ℝ), ← Finset.smul_sum]
          rw [← hb, sub_self, add_zero]
        funext i; refine Fin.cases ?_ (fun i => ?_) i
        · simp [Finset.sum_apply]
        · rw [Finset.sum_apply]; show c i = _; conv_lhs => rw [← q1]
          rw [Finset.sum_apply]; rfl
      have nn : ∀ v ∈ Finset.univ, 0 ≤ b v * (l f ⬝ᵥ x (e v)) := fun v _ => mul_nonneg (b0 v).le (Ps.nn f _)
      have ev : l f ⬝ᵥ up 0 c = ∑ v, b v * (l f ⬝ᵥ x (e v)) := by rw [hb', dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
      rw [ev]
    · exact Finset.sum_nonneg nn
    · refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun q => hf ?_
      have z := (Finset.sum_eq_zero_iff_of_nonneg nn).1 q.symm
      obtain ⟨t, ht⟩ := Ps.kf f0 (l f) fun w hw => by
        obtain ⟨v, rfl⟩ := (z0 w).1 ((ts _ _).1 hw)
        exact (mul_eq_zero.1 (z v (Finset.mem_univ v))).resolve_left (b0 v).ne'
      exact Ps.jf f0 f t ht

/-! ### The box and the division of its boundary -/

/-- the vertices of the box `[-1,1]³` in the hyperplane `x₀ = 1` -/
noncomputable def Wb (s : Fin 3 → Bool) : E4 := tE (bx 1 s)
/-- the 2-faces of the box, as sets of vertices -/
noncomputable def sq (f : Fin 3 × Bool) : Finset (Fin 3 → Bool) := Finset.univ.filter fun s => s f.1 ≠ f.2
theorem mem_sq {f : Fin 3 × Bool} {s : Fin 3 → Bool} : s ∈ sq f ↔ s f.1 ≠ f.2 := by simp [sq]
/-- **The division of the boundary of the box.** Source: "Cut each square face of B into two triangles along the diagonal through its first vertex, for an order of the names of the vertices of B, and cut the faces of all boxes in the same way." The sets of the vertices of the chosen triangles and of their edges and vertices, and the empty set. -/
def Cut (ord : LinearOrder (Fin 3 → Bool)) : Set (Finset (Fin 3 → Bool)) := {σ | ∃ f, Pull (Faces Wb (Set.range sq)) (sq f) σ}

theorem cube : ∃ mq : Fin 3 × Bool → EV 4, Pol (bx (1 : M4)) mq ∧ ∀ f s, mq f ⬝ᵥ bx 1 s = 0 ↔ s ∈ sq f := by
  obtain ⟨m, F⟩ := box_fam (S := Unit) (A := fun _ => (1 : M4)) (fun _ _ => continuous_const) fun _ => by simp
  exact ⟨m (), F.pol (), fun f s => (F.tab () f s).trans mem_sq.symm⟩

theorem sq_fan (ord : LinearOrder (Fin 3 → Bool)) : IsFan Wb (Set.range sq) := by
  obtain ⟨mq, P, tb⟩ := cube
  refine list_of ?_ ?_
  · rintro _ ⟨f, rfl⟩
    obtain ⟨q, hq⟩ := P.pos
    exact ⟨Set.empty_subset _, fE q, fun v _ => ⟨(hq v).le, fun k => absurd k (hq v).ne', fun k => k.elim⟩⟩
  · rintro _ ⟨f, rfl⟩ _ ⟨f', rfl⟩
    have := meet_of (P := Wb) (F := (sq f : Set (Fin 3 → Bool))) (G := (sq f' : Set (Fin 3 → Bool))) (fE (mq f') - fE (mq f)) (fun v hv => ?_) fun v hv => ?_
    · exact ⟨this.1, this.2.2⟩
    · have : (fE (mq f') - fE (mq f)) (Wb v) = mq f' ⬝ᵥ bx 1 v - mq f ⬝ᵥ bx 1 v := rfl
      rw [this, (tb f v).2 hv, sub_zero]; exact ⟨P.nn f' v, tb f' v⟩
    · have : (fE (mq f') - fE (mq f)) (Wb v) = mq f' ⬝ᵥ bx 1 v - mq f ⬝ᵥ bx 1 v := rfl
      rw [this, (tb f' v).2 hv, zero_sub, neg_eq_zero]; exact ⟨neg_nonpos.2 (P.nn f v), tb f v⟩

theorem cut_down {ord : LinearOrder (Fin 3 → Bool)} {σ σ' : Finset (Fin 3 → Bool)} (h : σ ∈ Cut ord) (s : σ' ⊆ σ) : σ' ∈ Cut ord := by
  obtain ⟨f, h⟩ := h; exact ⟨f, ((pulling_cones (sq_fan ord)).2.2.1 _ _ h).2.2 σ' s⟩

/-- the cones over the chosen triangles from the centre fill the cone over the box -/
theorem box_star (ord : LinearOrder (Fin 3 → Bool)) {b : (Fin 3 → Bool) → ℝ} (b0 : ∀ s, 0 ≤ b s) : ∃ (t : ℝ) (w : (Fin 3 → Bool) → ℝ), 0 ≤ t ∧ (∀ s, 0 ≤ w s) ∧ supp w ∈ Cut ord ∧ ∑ s, b s • Wb s = t • tE (Pi.single 0 1) + ∑ s, w s • Wb s := by
  obtain ⟨mq, P, tb⟩ := cube
  have hc : ∀ f, 0 < mq f ⬝ᵥ (Pi.single 0 1 : EV 4) := fun f => by
    have e : (Pi.single 0 1 : EV 4) = (1 / 2 : ℝ) • (bx 1 (fun _ => f.2) + bx 1 fun _ => !f.2) := by
      have := wb_neg fun _ => f.2
      have e2 : ∀ s, bx (1 : M4) s = wb s := fun s => one_mulVec _
      rw [e2, e2, this, smul_smul]; norm_num
    have h1 := P.nn f (fun _ => f.2)
    have h2 : 0 < mq f ⬝ᵥ bx 1 (fun _ => f.2) := lt_of_le_of_ne h1 fun k => mem_sq.1 ((tb f _).1 k.symm) rfl
    rw [e, dotProduct_smul, dotProduct_add, smul_eq_mul]; have := P.nn f (fun _ => !f.2); linarith
  obtain ⟨f, t, b', t0, b0', sb, ez⟩ := PL.M6.Straight.star_ex P tb hc (z := ∑ s, b s • bx 1 s) ⟨b, b0, rfl⟩
  obtain ⟨w, w0, p, ew⟩ := ((pulling_cones (sq_fan ord)).2.1 _ ⟨_, ⟨f, rfl⟩, sf_iff.2 (SF.self _)⟩ (∑ s, b' s • Wb s)).1 ⟨b', b0', fun s hs => sb s (mem_supp.1 hs), rfl⟩
  refine ⟨t, w, t0, w0, ⟨f, p⟩, ?_⟩
  rw [← ew]
  have := congrArg tE ez
  simp only [map_add, map_sum, map_smul] at this
  exact this

theorem ord_ext {A N : Type} [Fintype N] (ord : LinearOrder A) {j : A → N} (hj : Function.Injective j) : ∃ o : LinearOrder N, ∀ a b, ord.le a b → o.le (j a) (j b) := by
  let f : N → Lex (A ⊕ Fin (Fintype.card N)) := fun n => if h : ∃ a, j a = n then toLex (.inl h.choose) else toLex (.inr (Fintype.equivFin N n))
  have fj : ∀ a, f (j a) = toLex (.inl a) := fun a => by
    have h : ∃ a', j a' = j a := ⟨a, rfl⟩
    simp only [f, dite_eq_left h]; rw [hj h.choose_spec]
  have fi : Function.Injective f := fun n n' e => by
    by_cases h : ∃ a, j a = n
    · obtain ⟨a, rfl⟩ := h
      by_cases h' : ∃ a, j a = n'
      · obtain ⟨a', rfl⟩ := h'; rw [fj, fj] at e; rw [Sum.inl.inj (toLex.injective e)]
      · rw [fj] at e; simp only [f, dite_eq_right h'] at e; exact absurd (toLex.injective e) (by simp)
    · by_cases h' : ∃ a, j a = n'
      · obtain ⟨a', rfl⟩ := h'; rw [fj] at e; simp only [f, dite_eq_right h] at e; exact absurd (toLex.injective e) (by simp)
      · simp only [f, dite_eq_right h, dite_eq_right h'] at e; exact (Fintype.equivFin N).injective (Sum.inr.inj (toLex.injective e))
  refine ⟨LinearOrder.lift' f fi, fun a b h => ?_⟩
  show f (j a) ≤ f (j b)
  rw [fj, fj]; exact Sum.Lex.inl_le_inl_iff.2 h

theorem pull_map {A N : Type} [Fintype A] [Fintype N] [LinearOrder A] [LinearOrder N] {j : A ↪ N} (mono : ∀ a b, a ≤ b → j a ≤ j b) {ℱ : Set (Finset A)} {ℱ' : Set (Finset N)} (h : ∀ G ∈ ℱ, G.map j ∈ ℱ') {F σ : Finset A} (p : Pull ℱ F σ) : Pull ℱ' (F.map j) (σ.map j) := by
  have lo : ∀ {F : Finset A} {m : A}, (∀ v ∈ F, m ≤ v) → ∀ v ∈ F.map j, j m ≤ v := fun {F m} k v hv => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv; exact mono _ _ (k a ha)
  induction p with
  | nil hF => rw [Finset.map_empty]; exact .nil (h _ hF)
  | stay hF hm k s n _ ih => exact .stay (h _ hF) (Finset.mem_map_of_mem _ hm) (lo k) (Finset.map_subset_map.2 s) (fun q => n ((Finset.mem_map' _).1 q)) ih
  | add hF hm k s n _ ih => rw [Finset.map_insert]; exact .add (h _ hF) (Finset.mem_map_of_mem _ hm) (lo k) (Finset.map_subset_map.2 s) (fun q => n ((Finset.mem_map' _).1 q)) ih

theorem inter_r {N : Type} [LinearOrder N] {F G : Finset N} (h : G ⊆ F) : F ∩ G = G := Finset.inter_eq_right.2 h

theorem top_face {N : Type} [Fintype N] {P : N → E4} {C G : Set N} (h : SF P C G) (sp : Submodule.span ℝ (P '' G) = ⊤) : G = C := by
  obtain ⟨s, l, hl⟩ := h
  have z : l = 0 := LinearMap.ext_on sp (by rintro _ ⟨i, hi, rfl⟩; exact (hl i (s hi)).2.2 hi)
  exact Set.Subset.antisymm s fun i hi => (hl i hi).2.1 (by rw [z]; rfl)

theorem cone_map {N M : Type} [Fintype N] [Fintype M] {P : N → E4} {P' : M → E4} {j : N → M} (hj : Function.Injective j) (hP : ∀ i, P' (j i) = P i) {s : Set N} {x : E4} : x ∈ cone P' (j '' s) ↔ x ∈ cone P s := by
  constructor
  · intro h
    obtain ⟨w, w0, w1, rfl⟩ := cone_supp h
    have : ∑ i, w i • P' i = ∑ i, w (j i) • P i := by
      refine (Fintype.sum_of_injective j hj _ _ (fun q hq => ?_) fun i => by rw [hP]).symm
      rw [show w q = 0 by by_contra k; obtain ⟨i, -, r⟩ := w1 q (mem_supp.2 k); exact hq ⟨i, r⟩, zero_smul]
    rw [this]
    exact mem_cone_of (fun i => w0 _) fun i hi => by
      obtain ⟨i', a, r⟩ := w1 (j i) (mem_supp.2 (mem_supp (f := fun i => w (j i)) |>.1 hi)); exact hj r ▸ a
  · intro h
    obtain ⟨w, w0, w1, rfl⟩ := cone_supp h
    simp only [← hP]
    exact sum_cone w0 fun i hi => ⟨i, w1 i (mem_supp.2 hi), rfl⟩

theorem li_map {N M : Type} {P : N → E4} {P' : M → E4} {j : N → M} (hP : ∀ i, P' (j i) = P i) {s : Set N} (li : LinearIndependent ℝ fun i : s => P i) : LinearIndependent ℝ fun i : (j '' s : Set M) => P' i := by
  choose t t1 t2 using fun i : (j '' s : Set M) => i.2
  have := li.comp (fun i => (⟨t i, t1 i⟩ : s)) fun i i' k => Subtype.ext (by rw [← t2 i, ← t2 i', Subtype.mk.inj k])
  convert this using 1
  funext i; show P' i = P (t i); rw [← hP, t2]

/-- **The filling of the box** `B(y) = c + r N B`, for all `y ∈ S` with one table `Q`: `PN y` are the rays, `ei` the names of the vertices of the small copy `c + r'(F - c)` of the body, `eo` those of the outer boundary `c + 2r'(F - c)` of its collar, `bn` those of the vertices of the box. The cones of `Q` fill the cone over the box (`inside`, `cover`); the boundary of the box is divided into the chosen triangles (`bdry`); the cone over the small copy is one cone (`cell`), its collar has one frustum over each 2-face (`coll`), and each other cone of full dimension is simplicial (`simp`). -/
structure Filling (ord : LinearOrder (Fin 3 → Bool)) {S U : Type} [TopologicalSpace S] (T : Set (Finset U)) (p : S → U → EV 4) (c : S → EV 4) (A : S → M4) (r r' : ℝ) {N : Type} [Fintype N] (PN : S → N → E4) (Q : Set (Set N)) (ei eo : U → N) (bn : (Fin 3 → Bool) → N) : Prop where
  cont : ∀ i, Continuous fun y => PN y i
  names : Function.Injective (Sum.elim (Sum.elim ei eo) bn)
  inner : ∀ y a, PN y (ei a) = tE (c y + r' • (p y a - c y))
  outer : ∀ y a, PN y (eo a) = tE (c y + (2 * r') • (p y a - c y))
  box : ∀ y s, PN y (bn s) = tE (c y + r • (bx (A y) s - c y))
  list : ∀ y, Cx (PN y) Q
  inside : ∀ y, ∀ s ∈ Q, ∀ x ∈ cone (PN y) s, x ∈ cone (PN y) (Set.range bn)
  cover : ∀ y, ∀ x ∈ cone (PN y) (Set.range bn), ∃ s ∈ Q, x ∈ cone (PN y) s
  bdry : ∀ σ ∈ Cut ord, bn '' (σ : Set (Fin 3 → Bool)) ∈ Q
  cell : Set.range ei ∈ Q
  coll : ∀ B ∈ T, Frustum ei eo B ∈ Q
  simp : ∀ y, ∀ t ∈ Q, Submodule.span ℝ (PN y '' t) = ⊤ → t = Set.range ei ∨ (∃ B ∈ T, t = Frustum ei eo B) ∨ LinearIndependent ℝ fun i : t => PN y i

theorem tE_cont {S : Type} [TopologicalSpace S] {u : S → EV 4} (h : CV (Cn S) u) : Continuous fun y => tE (u y) := (PiLp.continuous_toLp 2 _).comp (continuous_pi h)

theorem bx_one (A : M4) (s : Fin 3 → Bool) : bx A s = A *ᵥ bx 1 s := by have := bx_mul A s; rwa [pT_one] at this

theorem col_zero (A : M4) : A *ᵥ (Pi.single 0 1 : EV 4) = fun i => A i 0 := by funext i; simp [mulVec, dotProduct, Pi.single_apply]

/-- **Section 10, part (3): the filling of the box.** Source: "Scale everything by r/s. This fills the box B_j(y) with the cell F'_j = c_j + r'D_j, r' = r/s, with its collar, and with simplices."
Let `F` be a continuous family over a compact space of bodies in the hyperplanes `φ = 1` with triangles as 2-faces, `c` an inner point, and `A y = (c | N)` with the frame `N` of a corner. For each `r > 0`, each order of the vertices of the box, and each large `s` there is a filling of the box `c + r N B` (see `Filling`) with `r' = r/s`.
Hand proof: (f) to (i) of the second comment.
Fidelity: SAME as the sentence, for one box, with these differences. The number s is any number above a bound s₀ (the print: "a large constant s"). The frustum from D_j to 2D_j is glued in after the second end is enlarged, and not before; so the collar of F'_j ends at c_j + 2r'D_j, and its width is 1 + ϱ = 2 for all y, and not the printed number 2sN(y)/(s + 1). The use of the width in the print, one positive number below all widths, holds with ϱ = 1. The number r is any positive number. No hypothesis about slabs: the slab is `slab_to_box` with t = 2. -/
theorem box_filling {S U Φ : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S] [Fintype U] [Fintype Φ] (ord : LinearOrder (Fin 3 → Bool)) {p : S → U → EV 4} {m : S → Φ → EV 4} {Z : Φ → U → Prop} (F : Fam (Cn S) p m Z) (tri : ∀ B, {v | Z B v}.ncard = 3)
    {φ c : S → EV 4} (hφ : CV (Cn S) φ) (hc : CV (Cn S) c) (one : ∀ y v, φ y ⬝ᵥ p y v = 1) (oc : ∀ y, φ y ⬝ᵥ c y = 1) (inn : ∀ y B, 0 < m y B ⬝ᵥ c y)
    {v0 v1 v2 v3 : U} {f f' : Φ} (C : Cor Z v0 v1 v2 v3 f f') {A : S → M4} (Ar : ∀ i j, Continuous fun y => A y i j) (A0 : ∀ y, (A y).det ≠ 0) (c0 : ∀ y, c y = fun i => A y i 0)
    (e1 : ∀ y, p y v1 - p y v0 = fun i => A y i 1) (e2 : ∀ y, p y v2 - p y v0 = fun i => A y i 2) (e3 : ∀ y, p y v3 - p y v0 = fun i => A y i 3) {r : ℝ} (r0 : 0 < r) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, s0 ≤ s → ∃ (N : Type) (_ : Fintype N) (PN : S → N → E4) (Q : Set (Set N)) (ei eo : U → N) (bn : (Fin 3 → Bool) → N), Filling ord (Tri Z) p c A r (r / s) PN Q ei eo bn := by
  obtain ⟨W, Φ', _, _, x, l, Zs, e, e', f0, f1, Q⟩ := slab_to_box F hφ hc one oc C Ar A0 c0 e1 e2 e3 two_pos
  have hF := cnF S
  have ck : ∀ y (k : Fin 3), φ y ⬝ᵥ (fun i => A y i k.succ) = 0 := fun y k => by
    fin_cases k
    · show φ y ⬝ᵥ (fun i => A y i 1) = 0; rw [← e1, dotProduct_sub, one, one, sub_self]
    · show φ y ⬝ᵥ (fun i => A y i 2) = 0; rw [← e2, dotProduct_sub, one, one, sub_self]
    · show φ y ⬝ᵥ (fun i => A y i 3) = 0; rw [← e3, dotProduct_sub, one, one, sub_self]
  have hb : ∀ y s, φ y ⬝ᵥ bx (A y) s = 1 := fun y s => by
    rw [bx_col, dotProduct_add, dotProduct_sum, ← c0, oc]; simp only [dotProduct_smul, ck, smul_zero, Finset.sum_const_zero, add_zero]
  have M0 : ∀ y, A y *ᵥ Pi.single 0 1 = c y := fun y => by rw [col_zero, c0]
  obtain ⟨K, K0, hK⟩ := bigK (ι := {f // f ≠ f0 ∧ f ≠ f1}) (a := fun y f => l y f.1 ⬝ᵥ up 1 0) (b := fun y f => l y f.1 ⬝ᵥ up 1 (c y)) (fun f => CV.dot hF (Q.fam.lr f.1) fun _ => continuous_const)
    (fun f => CV.dot hF (Q.fam.lr f.1) (CV.up (r := fun _ => (1 : ℝ)) continuous_const hc)) fun y f => by have := box_pos Q hb y f.1 f.2.2; rwa [M0] at this
  refine ⟨max (K + 1) 2, lt_of_lt_of_le two_pos (le_max_right _ _), fun s hs => ?_⟩
  have s1 : 1 < s := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hs)
  have sK : K ≤ s - 1 := by have := (le_max_left (K + 1) 2).trans hs; linarith
  have sp : 0 < s := by linarith
  have ρ0 : 0 < r / s := div_pos r0 sp
  have n1 : ∀ v, ¬ Zs f1 (e v) := fun v q => by
    obtain ⟨u, hu⟩ := (Q.z1 _).1 q; exact Q.dj u (hu ▸ (Q.z0 _).2 ⟨v, rfl⟩)
  have H := fun y => shl_of (F.pol y) (F.tab y) tri (one y) (oc y) (inn y) (A0 y) (c0 y) (ck y) (Q.fam.pol y) (Q.fam.tab y) (fun v => Q.x0 y v) (Q.l0 y) (Q.l1 y) Q.z0 n1 Q.ne Q.i0 s1 ρ0 fun f a b => hK (s - 1) sK y ⟨f, a, b⟩
  let j : (Fin 3 → Bool) ↪ W ⊕ U := ⟨fun s => .inl (e' s), fun a b h => Q.i1 (Sum.inl.inj h)⟩
  obtain ⟨oN, mono⟩ := ord_ext ord j.injective
  let _ : LinearOrder (W ⊕ U) := oN
  let PN : S → W ⊕ U → E4 := fun y => fP (fun w => (if Zs f1 w then s else 1) • x y w) (prS (φ y) (c y) (r / s) ((s - 1) / s)) (fun v => (r / s) • Fin.tail ((A y)⁻¹ *ᵥ (p y v - c y))) (tE (c y)) (tE ∘ₗ colN (A y))
  let y0 : S := Classical.arbitrary S
  let QQ : Set (Set (W ⊕ U)) := PulledPart (PN y0) (kA e (Tri Z)) (dB Zs U f0 f1)
  have hQ : ∀ y, PulledPart (PN y) (kA e (Tri Z)) (dB Zs U f0 f1) = QQ := fun y => (H y).table (H y0)
  have dN : ∀ y v, colN (A y) (Fin.tail ((A y)⁻¹ *ᵥ (p y v - c y))) = p y v - c y := fun y v => colN_tail (A0 y) (c0 y) (oc y) (ck y) (by rw [dotProduct_sub, one, oc, sub_self])
  have pin : ∀ y a, PN y (.inr a) = tE (c y + (r / s) • (p y a - c y)) := fun y a => by
    show tE (c y) + tE (colN (A y) ((r / s) • _)) = _
    rw [map_smul, dN, map_add]
  have pout : ∀ y a, PN y (.inl (e a)) = tE (c y + (2 * (r / s)) • (p y a - c y)) := fun y a => by
    refine ((H y).out a).trans ?_
    show tE (c y) + tE (colN (A y) ((2 : ℝ) • (r / s) • _)) = _
    simp only [map_smul, dN, map_add, smul_smul]
  have pbox : ∀ y t, PN y (.inl (e' t)) = tE (c y + r • (bx (A y) t - c y)) := fun y t => by
    show prS _ _ _ _ ((if Zs f1 (e' t) then s else 1) • x y (e' t)) = _
    rw [ite_eq_left ((Q.z1 _).2 ⟨t, rfl⟩), Q.x1, hb, map_smul, prS_up, map_sub, map_smul, homL_one _ (hb y t), homL_one _ (oc y), ← map_smul]
    congr 1; funext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, sub_self, mul_zero, add_zero]; field_simp; ring
  have rb : Set.range (fun s => (.inl (e' s) : W ⊕ U)) = (cC Zs U f1 : Set (W ⊕ U)) := by
    ext i; rw [mem_cC]; constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl, (Q.z1 _).2 ⟨t, rfl⟩⟩
    · rintro ⟨w, rfl, z⟩; obtain ⟨t, rfl⟩ := (Q.z1 w).1 z; exact ⟨t, rfl⟩
  have rK : Set.range (fun a => (.inr a : W ⊕ U)) = (cK W U : Set (W ⊕ U)) := by
    ext i; rw [mem_cK]; exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  have rF : ∀ B, Frustum (fun a => (.inr a : W ⊕ U)) (fun a => .inl (e a)) B = (cFr e B : Set (W ⊕ U)) := fun B => by
    ext i; rw [mem_cFr]; rfl
  refine ⟨W ⊕ U, inferInstance, PN, QQ, fun a => .inr a, fun a => .inl (e a), fun s => .inl (e' s), ?_, ?_, pin, pout, pbox, fun y => ?_, fun y t ht x hx => ?_, fun y x hx => ?_, ?_, ?_, fun B hB => ?_, fun y t ht st => ?_⟩
  · rintro (w | a)
    · have hX : CV (Cn S) fun y => (if Zs f1 w then s else 1) • x y w := CV.smul hF (r := fun _ => if Zs f1 w then s else 1) continuous_const (Q.fam.xr w)
      have hv : CV (Cn S) fun y => Fin.tail ((if Zs f1 w then s else 1) • x y w) - ((s - 1) / s * ((if Zs f1 w then s else 1) • x y w) 0) • c y :=
        CV.sub hF (CV.tail hX) (CV.smul hF (r := fun y => (s - 1) / s * ((if Zs f1 w then s else 1) • x y w) 0) (continuous_const.mul (hX 0)) hc)
      have hw := tE_cont (CV.add hF (CV.smul hF (r := fun _ => r / s) continuous_const hv) (CV.smul hF (r := fun y => (1 - r / s) * (φ y ⬝ᵥ (Fin.tail ((if Zs f1 w then s else 1) • x y w) - ((s - 1) / s * ((if Zs f1 w then s else 1) • x y w) 0) • c y))) (continuous_const.mul (CV.dot hF hφ hv)) hc))
      refine hw.congr fun y => ?_
      rw [← homL_apply]; rfl
    · simp only [pin]
      exact tE_cont (CV.add hF hc (CV.smul hF (r := fun _ => r / s) continuous_const (CV.sub hF (F.xr a) hc)))
  · have q1 : ∀ a t, e a ≠ e' t := fun a t h => Q.dj t (h ▸ (Q.z0 _).2 ⟨a, rfl⟩)
    rintro ((a | a) | t) ((a' | a') | t') h
    · rw [Sum.inr.inj h]
    · cases h
    · cases h
    · cases h
    · rw [Q.i0 (Sum.inl.inj h)]
    · exact absurd (Sum.inl.inj h) (q1 _ _)
    · cases h
    · exact absurd (Sum.inl.inj h).symm (q1 _ _)
    · rw [Q.i1 (Sum.inl.inj h)]
  · rw [← hQ y]; exact (H y).fill_cx
  · rw [rb]; exact (H y).fill_sub hx
  · rw [rb] at hx; rw [← hQ y]; exact (H y).fill_cov hx
  · -- the boundary
    obtain ⟨mq, Pq, tq⟩ := cube
    let LI : E4 →ₗ[ℝ] E4 := tE ∘ₗ mulVecLin (A y0)⁻¹ ∘ₗ homL (φ y0) (c y0) r⁻¹ ∘ₗ (WithLp.linearEquiv 2 ℝ (EV 4)).toLinearMap
    let LE : E4 →ₗ[ℝ] E4 := tE ∘ₗ homL (φ y0) (c y0) r ∘ₗ mulVecLin (A y0) ∘ₗ (WithLp.linearEquiv 2 ℝ (EV 4)).toLinearMap
    have le : ∀ t, LE (Wb t) = PN y0 (.inl (e' t)) := fun t => by
      rw [pbox, ← homL_one r (hb y0 t), bx_one]; rfl
    have li : ∀ t, LI (PN y0 (.inl (e' t))) = Wb t := fun t => by
      rw [pbox, ← homL_one r (hb y0 t)]
      show tE ((A y0)⁻¹ *ᵥ homL _ _ r⁻¹ (homL _ _ r (bx (A y0) t))) = _
      rw [homL_inv (oc y0) (inv_mul_cancel₀ r0.ne'), bx_one, mulVec_mulVec, nonsing_inv_mul _ (A0 y0).isUnit, one_mulVec]; rfl
    have ridge : ∀ f, ∃ f2, f2 ≠ f0 ∧ f2 ≠ f1 ∧ SF (PN y0) (cC Zs U f2 : Set (W ⊕ U)) ((sq f).map j : Finset (W ⊕ U)) := fun f => by
      have ev : ∀ t, (fE (mq f) ∘ₗ LI) (PN y0 (.inl (e' t))) = mq f ⬝ᵥ bx 1 t := fun t => by rw [LinearMap.comp_apply, li]; rfl
      obtain ⟨f2, a1, a2, a3⟩ := (H y0).ridge (fun w hw => by obtain ⟨t, rfl⟩ := (Q.z1 w).1 hw; exact Q.dj t) (fE (mq f) ∘ₗ LI)
        (fun w hw => by obtain ⟨t, rfl⟩ := (Q.z1 w).1 hw; exact (Pq.nn f t).trans_eq (ev t).symm)
        ⟨e' fun _ => !f.2, (Q.z1 _).2 ⟨_, rfl⟩, (ev _).trans ((tq f _).2 (mem_sq.2 (by simp)))⟩
        ⟨e' fun _ => f.2, (Q.z1 _).2 ⟨_, rfl⟩, fun k => mem_sq.1 ((tq f _).1 ((ev _).symm.trans k)) rfl⟩ fun m' hm' => by
          obtain ⟨u, hu⟩ := form_vec (m' ∘ₗ LE ∘ₗ tE)
          have eu : ∀ t, u ⬝ᵥ bx 1 t = m' (PN y0 (.inl (e' t))) := fun t => by rw [← le]; exact (LinearMap.congr_fun hu (bx 1 t)).symm
          obtain ⟨t, ht⟩ := Pq.kf f u fun i hi => by rw [eu]; exact hm' _ ((Q.z1 _).2 ⟨i, rfl⟩) ((ev i).trans hi)
          refine ⟨t, fun w hw => ?_⟩
          obtain ⟨i, rfl⟩ := (Q.z1 w).1 hw
          refine (eu i).symm.trans ?_
          rw [ht, smul_dotProduct, smul_eq_mul]; congr 1; exact (ev i).symm
      have iff1 : ∀ t, Zs f2 (e' t) ↔ t ∈ sq f := fun t => (a3 _ ((Q.z1 _).2 ⟨t, rfl⟩)).trans (by rw [← tq f t, ← ev t]; rfl)
      refine ⟨f2, a1, a2, ((H y0).tC a2 _).2 ⟨fun i hi => ?_, {f1}, fun w hw => ?_⟩⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hi); exact mem_cC.2 ⟨_, rfl, (iff1 t).2 ht⟩
      · rw [Finset.mem_coe, Finset.mem_map]; constructor
        · rintro ⟨t, ht, q⟩ g hg
          rw [Set.mem_singleton_iff.1 hg, ← Sum.inl.inj q]; exact (Q.z1 _).2 ⟨t, rfl⟩
        · intro k
          obtain ⟨t, rfl⟩ := (Q.z1 w).1 (k f1 rfl); exact ⟨t, (iff1 t).1 hw, rfl⟩
    have tr : ∀ {F G : Finset (Fin 3 → Bool)}, SF Wb (F : Set _) (G : Set _) → SF (PN y0) (F.map j : Finset (W ⊕ U)) (G.map j : Finset (W ⊕ U)) := fun {F G} ⟨a, q, hq⟩ => by
      refine ⟨Finset.coe_subset.2 (Finset.map_subset_map.2 (Finset.coe_subset.1 a)), q ∘ₗ LI, fun i hi => ?_⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hi)
      have : (q ∘ₗ LI) (PN y0 (j t)) = q (Wb t) := congrArg q (li t)
      rw [this, Finset.mem_coe, Finset.mem_map']; exact hq t ht
    have hG : ∀ G ∈ Faces Wb (Set.range sq), G.map j ∈ Faces (PN y0) (kA e (Tri Z) ∪ dB Zs U f0 f1) := by
      rintro G ⟨_, ⟨f, rfl⟩, h⟩
      obtain ⟨f2, a1, a2, a3⟩ := ridge f
      exact ⟨_, .inr ⟨f2, a1, a2, rfl⟩, sf_iff.2 (a3.trans (tr (sf_iff.1 h)))⟩
    rintro σ ⟨f, h⟩
    obtain ⟨f2, a1, a2, a3⟩ := ridge f
    have h1 := pull_map (j := j) mono hG h
    have h1' : ∀ X, X = (sq f).map j → Pull (Faces (PN y0) (kA e (Tri Z) ∪ dB Zs U f0 f1)) X (σ.map j) := by rintro _ rfl; exact h1
    have m1 : cC Zs U f2 ∈ Faces (PN y0) (kA e (Tri Z) ∪ dB Zs U f0 f1) := ⟨_, .inr ⟨f2, a1, a2, rfl⟩, sf_iff.2 (SF.self _)⟩
    have m2 : (sq f).map j ∈ Faces (PN y0) (kA e (Tri Z) ∪ dB Zs U f0 f1) := ⟨_, .inr ⟨f2, a1, a2, rfl⟩, sf_iff.2 a3⟩
    have h2 := (((pulling_cones (H y0).cells).2.2.2 _ m1 _ m2 (σ.map j)).1.2 (h1' _ (inter_r (Finset.coe_subset.1 a3.1)))).1
    exact .inr ⟨_, ⟨f2, a1, a2, rfl⟩, σ.map j, (Finset.coe_map j σ).symm, h2⟩
  · rw [rK]; exact .inl ⟨_, .inl rfl, SF.self _⟩
  · rw [rF]; exact .inl ⟨_, .inr ⟨B, hB, rfl⟩, SF.self _⟩
  · rw [← hQ y] at ht
    rcases ht with ⟨D, rfl | ⟨B, hB, rfl⟩, h⟩ | ⟨D, hD, σ, rfl, h⟩
    · rw [rK]; exact .inl (top_face h st)
    · exact .inr (.inl ⟨B, hB, by rw [rF]; exact top_face h st⟩)
    · exact .inr (.inr ((pulling_cones (H y).cells).2.2.1 D σ h).2.1)

/-! ### All boxes: the replacement in the fans of (2) -/

section all
variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}

/-- **The fans of part (2).** Source: "So Step (secant) gives a family of complete fans with one table … So these fans contain the cones over the boxes B_j(y) as unions of cones, with the chosen triangles on the boundary." `v y` are the rays and `K0` is the one table of complete simplicial fans over `S`; `z j` is the name of the centre `c_j` of the box `B_j(y) = c_j + r N_j B`, `b j` are the names of its vertices; the cones with the ray `c_j` are the cones over the chosen triangles from the centre; and the cones over two boxes meet in 0 only (part (1)). -/
structure BoxFans (ord : LinearOrder (Fin 3 → Bool)) (c : J → S → EV 4) (A : J → S → M4) (r : ℝ) {W : Type} [Fintype W] (v : S → W → E4) (K0 : Set (Set W)) (z : J → W) (b : J → (Fin 3 → Bool) → W) : Prop where
  cont : ∀ w, Continuous fun y => v y w
  fan : ∀ y, PL.M6.Secant.IsFan (v y) K0
  simp : ∀ y, ∀ t ∈ K0, LinearIndependent ℝ fun i : t => v y i
  inj : ∀ j, Function.Injective (b j)
  centre : ∀ y j, v y (z j) = tE (c j y)
  box : ∀ y j s, v y (b j s) = tE (c j y + r • (bx (A j y) s - c j y))
  star : ∀ j t, (t ∈ K0 ∧ z j ∈ t) ↔ ∃ σ ∈ Cut ord, t = insert (z j) (b j '' (σ : Set (Fin 3 → Bool)))
  apart : ∀ y i j, i ≠ j → ∀ x, x ∈ cone (v y) (Set.range (b i)) → x ∈ cone (v y) (Set.range (b j)) → x = 0

/-- **Section 10, part (3): the filling replaces the cones inside the boxes in the fans of (2).** Source: "The division of the boundary of B is the one that we take in (2), so this filling can replace the cones inside B_j(y) in the fans of (2). The resulting fans satisfy the conditions of a straight family for the systems (F'_1, …, F'_m), except that the frusta of the collars still have to be divided into simplices."
Let the bodies be in the normal form of the paper (`Cfg`), `A_j = (c_j | N_j)` (`ChartFrame`) continuous and invertible, and let there be fans of (2) for the boxes `B_j(y) = c_j + r N_j B` (`BoxFans`). Then for each large `s` there are fans `𝒦`, `u y` over `S` with one table and continuous rays such that: the old rays keep their places; the old cones without a centre `c_j` stay (`old '' t ∈ 𝒦`); each other cone lies in the cone over one box; and for each `y` the fan is a fan of part (3) (`CollarFan`) for `F'_j = c_j + r'D_j`, `r' = r/s`: the cone over F'_j is not divided, its collar has one frustum over each 2-face, and all other cones of full dimension are simplicial.
Hand proof: (j) and (k) of the second comment.
Fidelity: SAME as the two sentences, with the differences of `box_filling` (the width of the collar is 1 + ϱ = 2). The fans of (2) are a hypothesis, `BoxFans`, with the properties that the end of part (2) states; that there are such fans is part (2): `fans_exist` in `Joined.lean`. The bound for `s` is the same for all `j`. -/
theorem new_fans [CompactSpace S] [Nonempty S] (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {A : J → S → M4} (R : ChartFrame p Z c v0 v1 v2 v3 A) (Ar : ∀ j i k, Continuous fun y => A j y i k) (A0 : ∀ j y, (A j y).det ≠ 0) {r : ℝ} (r0 : 0 < r)
    {ord : LinearOrder (Fin 3 → Bool)} {W : Type} [Fintype W] {v : S → W → E4} {K0 : Set (Set W)} {z : J → W} {b : J → (Fin 3 → Bool) → W} (B : BoxFans ord c A r v K0 z b) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, s0 ≤ s → ∃ (M : Type) (_ : Fintype M) (old : W → M) (e o : ∀ j, U j → M) (𝒦 : Set (Set M)) (u : S → M → E4),
      Function.Injective old ∧ (∀ i, Continuous fun y => u y i) ∧ (∀ y w, u y (old w) = v y w) ∧ (∀ y j a, u y (e j a) = tE (c j y + (r / s) • (p y j a - c j y))) ∧
      (∀ t ∈ K0, (∀ j, z j ∉ t) → old '' t ∈ 𝒦) ∧ (∀ t ∈ 𝒦, (∃ t0 ∈ K0, (∀ j, z j ∉ t0) ∧ t = old '' t0) ∨ ∃ j, ∀ y, ∀ x ∈ cone (u y) t, x ∈ cone (v y) (Set.range (b j))) ∧
      ∀ y, CollarFan e o (fun j => Tri (Z j)) 𝒦 (u y) (fun j => tE (c j y)) (fun j => fE (φ j y)) (fun j => tE ∘ₗ colN (A j y)) (fun j a => (r / s) • Fin.tail ((A j y)⁻¹ *ᵥ (p y j a - c j y)))
        (fun j B => (r / s)⁻¹ • triForm (m y j) (Z j) (c j y) (colN (A j y)) B) (fun _ => 1) := by
  choose f f' cor using R.cor
  have loc := fun j => box_filling ord (C.fam j) (C.tri j) (C.fc j) (C.cc j) (fun y v => C.one y j v) (fun y => C.oc y j) (fun y B => C.inn y j B) (cor j) (Ar j) (A0 j) (R.c0 j) (R.e1 j) (R.e2 j) (R.e3 j) r0
  choose s0 s00 loc using loc
  refine ⟨∑ j, s0 j + 1, by have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (s00 j).le; linarith, fun s hs => ?_⟩
  have sj : ∀ j, s0 j ≤ s := fun j => by have := Finset.single_le_sum (fun j _ => (s00 j).le) (Finset.mem_univ j); linarith
  have sp : 0 < s := by have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (s00 j).le; linarith
  have ρ0 : 0 < r / s := div_pos r0 sp
  choose N iN PN Q ei eo bn H using fun j => loc j s (sj j)
  have ck : ∀ j y (k : Fin 3), φ j y ⬝ᵥ (fun i => A j y i k.succ) = 0 := fun j y k => by
    fin_cases k
    · show φ j y ⬝ᵥ (fun i => A j y i 1) = 0; rw [← R.e1, dotProduct_sub, C.one, C.one, sub_self]
    · show φ j y ⬝ᵥ (fun i => A j y i 2) = 0; rw [← R.e2, dotProduct_sub, C.one, C.one, sub_self]
    · show φ j y ⬝ᵥ (fun i => A j y i 3) = 0; rw [← R.e3, dotProduct_sub, C.one, C.one, sub_self]
  have hb : ∀ j y s, φ j y ⬝ᵥ bx (A j y) s = 1 := fun j y s => by
    rw [bx_col, dotProduct_add, dotProduct_sum, ← R.c0, C.oc]; simp only [dotProduct_smul, ck, smul_zero, Finset.sum_const_zero, add_zero]
  have bi : ∀ j, Function.Injective (bn j) := fun j s t h => Sum.inr.inj ((H j).names (a₁ := .inr s) (a₂ := .inr t) h)
  have ib : ∀ j a s, bn j s ≠ ei j a := fun j a s h => by have := (H j).names (a₁ := .inr s) (a₂ := .inl (.inl a)) h; cases this
  have ob : ∀ j a s, bn j s ≠ eo j a := fun j a s h => by have := (H j).names (a₁ := .inr s) (a₂ := .inl (.inr a)) h; cases this
  -- the names
  let ι : ∀ j, N j → W ⊕ Σ j, N j := fun j i => if h : ∃ s, bn j s = i then .inl (b j h.choose) else .inr ⟨j, i⟩
  have ιb : ∀ j s, ι j (bn j s) = .inl (b j s) := fun j s => by
    have h : ∃ t, bn j t = bn j s := ⟨s, rfl⟩
    simp only [ι, dite_eq_left h]; rw [bi j h.choose_spec]
  have ιo : ∀ j i, (∀ s, bn j s ≠ i) → ι j i = .inr ⟨j, i⟩ := fun j i h => by
    have h : ¬ ∃ s, bn j s = i := fun ⟨s, k⟩ => h s k
    simp only [ι, dite_eq_right h]
  have ιi : ∀ j, Function.Injective (ι j) := fun j i i' h => by
    by_cases k : ∃ s, bn j s = i
    · obtain ⟨s, rfl⟩ := k
      by_cases k' : ∃ s, bn j s = i'
      · obtain ⟨s', rfl⟩ := k'; rw [ιb, ιb] at h; rw [B.inj j (Sum.inl.inj h)]
      · push Not at k'; rw [ιb, ιo j i' k'] at h; cases h
    · push Not at k
      by_cases k' : ∃ s, bn j s = i'
      · obtain ⟨s', rfl⟩ := k'; rw [ιb, ιo j i k] at h; cases h
      · push Not at k'; rw [ιo j i k, ιo j i' k'] at h; exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2
  let PP : S → (W ⊕ Σ j, N j) → E4 := fun y => Sum.elim (v y) fun q => PN q.1 y q.2
  have Pι : ∀ y j i, PP y (ι j i) = PN j y i := fun y j i => by
    by_cases k : ∃ s, bn j s = i
    · obtain ⟨s, rfl⟩ := k; rw [ιb, (H j).box]; exact B.box y j s
    · push Not at k; rw [ιo j i k]; rfl
  have li : Function.Injective (Sum.inl : W → W ⊕ Σ j, N j) := Sum.inl_injective
  have Pl : ∀ y w, PP y (.inl w) = v y w := fun _ _ => rfl
  have rng : ∀ j, ι j '' Set.range (bn j) = Sum.inl '' Set.range (b j) := fun j => by
    rw [← Set.range_comp, ← Set.range_comp]; congr 1; funext s; exact ιb j s
  have cb : ∀ y j x, x ∈ cone (PN j y) (Set.range (bn j)) ↔ x ∈ cone (v y) (Set.range (b j)) := fun y j x => by
    rw [← cone_map (ιi j) (Pι y j), rng, cone_map li (Pl y)]
  -- the star of a centre is the cone over the box
  have cen : ∀ y j, tE (c j y) ∈ cone (v y) (Set.range (b j)) := fun y j => by
    have h1 : bx (A j y) (fun _ => true) + bx (A j y) (fun _ => false) = (2 : ℝ) • c j y := by
      have := wb_neg fun _ => true
      have e2 : ∀ s, bx (A j y) s = A j y *ᵥ wb s := fun s => rfl
      rw [e2, e2, ← mulVec_add, R.c0, ← col_zero, ← mulVec_smul, ← this]; rfl
    have h2 : tE (c j y) = (1 / 2 : ℝ) • v y (b j fun _ => true) + (1 / 2 : ℝ) • v y (b j fun _ => false) := by
      rw [B.box, B.box, ← map_smul, ← map_smul, ← map_add]; congr 1
      funext i
      have := congrFun h1 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      linear_combination -(r / 2) * this
    rw [h2]
    have hs : ∀ s, (1 / 2 : ℝ) • v y (b j s) ∈ cone (v y) (Set.range (b j)) := fun s => by
      have := sum_cone (P := v y) (A := Unit) (b := fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (nm := fun _ => b j s) (s := Set.range (b j)) fun _ _ => ⟨s, rfl⟩
      simpa using this
    exact PL.M6.Secant.cone_add (hs _) (hs _)
  have st1 : ∀ y j x, x ∈ cone (v y) (Set.range (b j)) → ∃ t ∈ K0, z j ∈ t ∧ x ∈ cone (v y) t := fun y j x hx => by
    obtain ⟨w, w0, w1, rfl⟩ := cone_supp hx
    have e1 : ∑ i, w i • v y i = ∑ s, w (b j s) • v y (b j s) := by
      refine (Fintype.sum_of_injective (b j) (B.inj j) _ _ (fun q hq => ?_) fun _ => rfl).symm
      rw [show w q = 0 by by_contra k; exact hq (w1 q (mem_supp.2 k)), zero_smul]
    let LE : E4 →ₗ[ℝ] E4 := tE ∘ₗ homL (φ j y) (c j y) r ∘ₗ mulVecLin (A j y) ∘ₗ (WithLp.linearEquiv 2 ℝ (EV 4)).toLinearMap
    have le : ∀ s, LE (Wb s) = v y (b j s) := fun s => by rw [B.box, ← homL_one r (hb j y s), bx_one]; rfl
    have le0 : LE (tE (Pi.single 0 1)) = tE (c j y) := by
      show tE (homL _ _ r (A j y *ᵥ Pi.single 0 1)) = _
      rw [col_zero, ← R.c0, homL_one r (C.oc y j), sub_self, smul_zero, add_zero]
    obtain ⟨t, w', t0, w0', hσ, ez⟩ := box_star ord (b := fun s => w (b j s)) fun s => w0 _
    have e2 := congrArg LE ez
    simp only [map_add, map_sum, map_smul, le, le0] at e2
    obtain ⟨m1, m2⟩ := (B.star j _).2 ⟨_, hσ, rfl⟩
    refine ⟨_, m1, m2, ?_⟩
    rw [e1, e2, ← B.centre]
    refine PL.M6.Secant.cone_add ?_ (sum_cone w0' fun s hs => .inr ⟨s, Finset.mem_coe.2 (mem_supp.2 hs), rfl⟩)
    have := sum_cone (P := v y) (A := Unit) (b := fun _ => t) (fun _ => t0) (nm := fun _ => z j) (s := insert (z j) (b j '' (supp w' : Set (Fin 3 → Bool)))) fun _ _ => .inl rfl
    simpa using this
  have st2 : ∀ y j, ∀ t ∈ K0, z j ∈ t → ∀ x ∈ cone (v y) t, x ∈ cone (v y) (Set.range (b j)) := fun y j t ht hz x hx => by
    obtain ⟨σ, -, rfl⟩ := (B.star j t).1 ⟨ht, hz⟩
    refine cone_trans' ?_ hx
    rintro i (rfl | ⟨s, -, rfl⟩)
    · rw [B.centre]; exact cen y j
    · exact gen_cone ⟨s, rfl⟩
  have nb : ∀ i j, i ≠ j → ∀ s t, b i s ≠ b j t := fun i j ij s t h => by
    obtain ⟨y⟩ := ‹Nonempty S›
    have := B.apart y i j ij (v y (b i s)) (gen_cone ⟨s, rfl⟩) (by rw [h]; exact gen_cone ⟨t, rfl⟩)
    have k := congrArg (fE (φ i y)) this
    rw [B.box, fE_apply, map_zero, dotProduct_add, dotProduct_smul, dotProduct_sub, hb, C.oc, sub_self, smul_zero, add_zero] at k
    exact one_ne_zero k
  let K0' : Set (Set (W ⊕ Σ j, N j)) := (fun s => Sum.inl '' s) '' K0
  let Q' : J → Set (Set (W ⊕ Σ j, N j)) := fun j => (fun s => ι j '' s) '' Q j
  let 𝒦 : Set (Set (W ⊕ Σ j, N j)) := {t ∈ K0' | ∀ j, (.inl (z j) : W ⊕ Σ j, N j) ∉ t} ∪ {s | ∃ j, s ∈ Q' j}
  have oz : ∀ {t : Set W}, (∀ j, (.inl (z j) : W ⊕ Σ j, N j) ∉ (Sum.inl '' t : Set (W ⊕ Σ j, N j))) ↔ ∀ j, z j ∉ t := fun {t} => forall_congr' fun j => not_congr li.mem_set_image
  have ins : ∀ y j, ∀ t ∈ Q' j, ∀ x ∈ cone (PP y) t, x ∈ cone (v y) (Set.range (b j)) := by
    rintro y j _ ⟨t, ht, rfl⟩ x hx
    exact (cb y j x).1 ((H j).inside y t ht x ((cone_map (ιi j) (Pι y j)).1 hx))
  have cx : ∀ y, Cx (PP y) 𝒦 := fun y => by
    refine replace_cx (z := fun j => .inl (z j)) ((cx_of_fan (B.fan y)).map li (Pl y)) (fun j => ((H j).list y).map (ιi j) (Pι y j)) ?_ ?_ ?_
    · intro j t ht x hx
      obtain ⟨t', h1, h2, h3⟩ := st1 y j x (ins y j t ht x hx)
      exact ⟨_, ⟨t', h1, rfl⟩, ⟨_, h2, rfl⟩, (cone_map li (Pl y)).2 h3⟩
    · rintro j _ ⟨t, ht, rfl⟩ hz _ ⟨t', ht', rfl⟩ hz'
      have hz := fun k => hz (li.mem_set_image.2 k)
      obtain ⟨σ, hσ, rfl⟩ := (B.star j t').1 ⟨ht', li.mem_set_image.1 hz'⟩
      have h1 := (H j).bdry (σ.filter fun s => b j s ∈ t) (cut_down hσ (Finset.filter_subset _ _))
      refine ⟨_, h1, ?_⟩
      beta_reduce
      rw [← Set.image_inter li, ← Set.image_comp]
      ext i; constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
        exact ⟨b j s, ⟨h3, .inr ⟨s, h2, rfl⟩⟩, (ιb j s).symm⟩
      · rintro ⟨w, ⟨h2, rfl | ⟨s, h3, rfl⟩⟩, rfl⟩
        · exact absurd h2 hz
        · exact ⟨s, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h3, h2⟩), ιb j s⟩
    · intro i j ij t ht t' ht'
      refine ⟨Set.eq_empty_of_forall_notMem ?_, fun x h1 h2 => B.apart y i j ij x (ins y i t ht x h1) (ins y j t' ht' x h2)⟩
      obtain ⟨t, -, rfl⟩ := ht
      obtain ⟨t', -, rfl⟩ := ht'
      rintro _ ⟨⟨q, -, rfl⟩, ⟨q', -, h⟩⟩
      by_cases k : ∃ s, bn i s = q
      · obtain ⟨s, rfl⟩ := k
        by_cases k' : ∃ s, bn j s = q'
        · obtain ⟨s', rfl⟩ := k'; rw [ιb, ιb] at h; exact nb i j ij s s' (Sum.inl.inj h).symm
        · push Not at k'; rw [ιb, ιo j q' k'] at h; cases h
      · push Not at k
        by_cases k' : ∃ s, bn j s = q'
        · obtain ⟨s', rfl⟩ := k'; rw [ιb, ιo i q k] at h; cases h
        · push Not at k'; rw [ιo i q k, ιo j q' k'] at h; exact ij (congrArg Sigma.fst (Sum.inr.inj h)).symm
  have fan : ∀ y, PL.M6.Secant.IsFan (PP y) 𝒦 := fun y => (cx y).fan fun x => by
    obtain ⟨t, ht, hx⟩ := (B.fan y).cover x
    by_cases k : ∃ j, z j ∈ t
    · obtain ⟨j, hj⟩ := k
      obtain ⟨t', h1, h2⟩ := (H j).cover y x ((cb y j x).2 (st2 y j t ht hj x hx))
      exact ⟨_, .inr ⟨j, t', h1, rfl⟩, (cone_map (ιi j) (Pι y j)).2 h2⟩
    · push Not at k; exact ⟨_, .inl ⟨⟨t, ht, rfl⟩, oz.2 k⟩, (cone_map li (Pl y)).2 hx⟩
  have fr : ∀ j B, ι j '' Frustum (ei j) (eo j) B = Frustum (fun a => ι j (ei j a)) (fun a => ι j (eo j a)) B := fun j B => by
    ext i; constructor
    · rintro ⟨_, ⟨a, ha, rfl | rfl⟩, rfl⟩
      exacts [⟨a, ha, .inl rfl⟩, ⟨a, ha, .inr rfl⟩]
    · rintro ⟨a, ha, rfl | rfl⟩
      exacts [⟨_, ⟨a, ha, .inl rfl⟩, rfl⟩, ⟨_, ⟨a, ha, .inr rfl⟩, rfl⟩]
  have rg : ∀ j, ι j '' Set.range (ei j) = Set.range fun a => ι j (ei j a) := fun j => (Set.range_comp _ _).symm
  refine ⟨W ⊕ Σ j, N j, inferInstance, .inl, fun j a => ι j (ei j a), fun j a => ι j (eo j a), 𝒦, PP, li, ?_, Pl, fun y j a => by rw [Pι, (H j).inner], fun t ht hz => .inl ⟨⟨t, ht, rfl⟩, oz.2 hz⟩, ?_, fun y => ?_⟩
  · rintro (w | ⟨j, i⟩)
    exacts [B.cont w, (H j).cont i]
  · rintro t (⟨⟨t0, h0, rfl⟩, h1⟩ | ⟨j, h⟩)
    exacts [.inl ⟨t0, h0, oz.1 h1, rfl⟩, .inr ⟨j, fun y => ins y j t h⟩]
  · have dN : ∀ j a, colN (A j y) (Fin.tail ((A j y)⁻¹ *ᵥ (p y j a - c j y))) = p y j a - c j y := fun j a => colN_tail (A0 j y) (R.c0 j y) (C.oc y j) (ck j y) (by rw [dotProduct_sub, C.one, C.oc, sub_self])
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j x => ?_, fun _ => one_pos, fan y, fun j a => ?_, fun j a => ?_, fun j => ?_, fun j B hB => ?_, ?_, ?_⟩
    · have Pb := (C.fam j).pol y
      have : Nonempty (Φ j) := pol_neF (by norm_num) Pb
      exact (body_of Pb ((C.fam j).tab y) (C.tri j) (pv_on Pb ((C.fam j).tab y) (C.tri j)) (pv_li Pb ((C.fam j).tab y) (C.tri j)) (C.one y j) (C.oc y j) (C.inn y j) (colN_inj (A0 j y)) (colN_ker (A0 j y) (R.c0 j y) (C.oc y j) (ck j y)) fun v => by rw [dN]; abel).smul ρ0
    · exact (WithLp.linearEquiv 2 ℝ (EV 4)).symm.injective.comp (colN_inj (A0 j y))
    · rw [fE_apply]; exact C.oc y j
    · have : fE (φ j y) x = φ j y ⬝ᵥ x.ofLp := rfl
      rw [this, colN_ker (A0 j y) (R.c0 j y) (C.oc y j) (ck j y)]
      exact exists_congr fun z => ⟨fun h => by show tE (colN (A j y) z) = x; rw [h]; rfl, fun h => by rw [← h]; rfl⟩
    · rw [Pι, (H j).inner]
      show _ = tE (c j y) + tE (colN (A j y) ((r / s) • _)); rw [map_smul, dN, map_add]
    · rw [Pι, (H j).outer]
      show _ = tE (c j y) + tE (colN (A j y) ((1 + 1 : ℝ) • (r / s) • _)); simp only [map_smul, dN, map_add, smul_smul]; norm_num
    · rw [← rg]; exact .inr ⟨j, _, (H j).cell, rfl⟩
    · rw [← fr]; exact .inr ⟨j, _, (H j).coll B hB, rfl⟩
    · have key : ∀ j (q : Two (U j)), two (fun a => ι j (ei j a)) (fun a => ι j (eo j a)) q = .inr ⟨j, Sum.elim (ei j) (eo j) q⟩ := fun j q => by
        rcases q with a | a
        exacts [ιo j _ (ib j a), ιo j _ (ob j a)]
      rintro ⟨i, q⟩ ⟨j, q'⟩ h
      have h : two (fun a => ι i (ei i a)) (fun a => ι i (eo i a)) q = two (fun a => ι j (ei j a)) (fun a => ι j (eo j a)) q' := h
      rw [key, key] at h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj h)
      rw [Sum.inl.inj ((H i).names (a₁ := .inl q) (a₂ := .inl q') (eq_of_heq h))]
    · rintro t (⟨⟨t0, h0, rfl⟩, h1⟩ | ⟨j, t0, h0, rfl⟩) sp'
      · exact .inr (.inr (li_map (Pl y) (B.simp y t0 h0)))
      · have im : PP y '' (ι j '' t0) = PN j y '' t0 := by rw [← Set.image_comp]; exact Set.image_congr fun i _ => Pι y j i
        beta_reduce at sp'
        rw [im] at sp'
        rcases (H j).simp y t0 h0 sp' with rfl | ⟨B, hB, rfl⟩ | h
        · exact .inl ⟨j, rg j⟩
        · exact .inr (.inl ⟨j, B, hB, fr j B⟩)
        · exact .inr (.inr (li_map (Pι y j) h))

/-- **The end of the proof of (∗), by the printed route from the fans of (2).** Source: "We do this in (4). … The result is a straight family for F." If there are fans of part (2) for the boxes, then the filling of the boxes and the growth of part (4) give a straight family for the `F_j` themselves.
Hand proof: `new_fans` with s ≥ 2r gives the fans with the collars of the F'_j = c_j + (r/s)D_j, and r' = r/s ≤ 1/2. The inequalities (1.3) of the chart and `growth_straight_of_system` (part (4): the division of the collars and the growth) give the straight family.
Fidelity: the printed route from (2) on. The fans of (2) are a hypothesis here (`BoxFans`); `straight_given` and `straight_family_for_F` have no such hypothesis, but another route. -/
theorem straight_of_boxes [CompactSpace S] [T2Space S] [Nonempty S] (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) {v0 v1 v2 v3 : ∀ j, U j} {A : J → S → M4} (R : ChartFrame p Z c v0 v1 v2 v3 A) (Ar : ∀ j i k, Continuous fun y => A j y i k) (A0 : ∀ j y, (A j y).det ≠ 0) {r : ℝ} (r0 : 0 < r)
    {ord : LinearOrder (Fin 3 → Bool)} {W : Type} [Fintype W] {v : S → W → E4} {K0 : Set (Set W)} {z : J → W} {b : J → (Fin 3 → Bool) → W} (B : BoxFans ord c A r v K0 z b) : PL.M6.Straight.Straight p := by
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let _ : ∀ j, LinearOrder (U j) := fun j => LinearOrder.lift' (Fintype.equivFin (U j)) (Equiv.injective _)
  obtain ⟨s0, s00, H⟩ := new_fans C R Ar A0 r0 B
  obtain ⟨M, _, old, e, o, 𝒦, u, -, cu, -, -, -, -, H⟩ := H (max s0 (2 * r)) (le_max_left _ _)
  have sr : 2 * r ≤ max s0 (2 * r) := le_max_right _ _
  have sp : 0 < max s0 (2 * r) := lt_of_lt_of_le s00 (le_max_left _ _)
  have ck : ∀ j y (k : Fin 3), φ j y ⬝ᵥ (fun i => A j y i k.succ) = 0 := fun j y k => by
    fin_cases k
    · show φ j y ⬝ᵥ (fun i => A j y i 1) = 0; rw [← R.e1, dotProduct_sub, C.one, C.one, sub_self]
    · show φ j y ⬝ᵥ (fun i => A j y i 2) = 0; rw [← R.e2, dotProduct_sub, C.one, C.one, sub_self]
    · show φ j y ⬝ᵥ (fun i => A j y i 3) = 0; rw [← R.e3, dotProduct_sub, C.one, C.one, sub_self]
  have dN : ∀ j y a, colN (A j y) (Fin.tail ((A j y)⁻¹ *ᵥ (p y j a - c j y))) = p y j a - c j y := fun j y a => colN_tail (A0 j y) (R.c0 j y) (C.oc y j) (ck j y) (by rw [dotProduct_sub, C.one, C.oc, sub_self])
  have ed : ∀ j y a, tE (c j y) + (tE ∘ₗ colN (A j y)) (Fin.tail ((A j y)⁻¹ *ᵥ (p y j a - c j y))) = WithLp.toLp 2 (p y j a) := fun j y a => by
    show tE (c j y) + tE (colN (A j y) _) = _; rw [dN, ← map_add, add_sub_cancel]; rfl
  have eg' : ∀ j y, fE (φ j y) = (eg φ j y).toLinearMap := fun j y => LinearMap.ext fun x => (eg_apply (φ := φ) j y x).symm
  simp only [eg'] at H
  have k := growth_straight_of_system (T := fun j => Tri (Z j)) (c := fun j y => tE (c j y)) (g := fun j y => eg φ j y) (d := fun j y a => Fin.tail ((A j y)⁻¹ *ᵥ (p y j a - c j y))) (N := fun j y => tE ∘ₗ colN (A j y)) (h := fun j y B => triForm (m y j) (Z j) (c j y) (colN (A j y)) B) (ϱ := fun _ _ => (1 : ℝ))
    (ρ := r / max s0 (2 * r)) (div_pos r0 sp) (by rw [div_le_one sp]; linarith) (fun j => tE_cont (C.cc j)) (fun j => (innerSL ℝ).continuous.comp (tE_cont (C.fc j))) (fun j a => by simp only [ed]; exact tE_cont ((C.fam j).xr a)) (fun _ => continuous_const) cu
    (fun j y => by
      have Pb := (C.fam j).pol y
      have : Nonempty (Φ j) := pol_neF (by norm_num) Pb
      exact body_of Pb ((C.fam j).tab y) (C.tri j) (pv_on Pb ((C.fam j).tab y) (C.tri j)) (pv_li Pb ((C.fam j).tab y) (C.tri j)) (C.one y j) (C.oc y j) (C.inn y j) (colN_inj (A0 j y)) (colN_ker (A0 j y) (R.c0 j y) (C.oc y j) (ck j y)) fun v => by rw [dN]; abel)
    (fun y i j ij a => by rw [ed, eg_apply]; exact C.lt y i j ij a) H
  simp only [ed] at k
  exact k

end all

end MarkedFacets.Remarks.Collar
