/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FlagChange
public import Library.MarkedFacesEveryDim.FlagAndSlab
public import Library.MarkedFacetsExact.EnlargeSlab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Steps 12.h and 12.i of the proof of Theorem H: slabs from frames, and slabs from refinements

PRINTED (Step 12.h): "Let $h>0$ on $D\setminus\{0\}$ and on $D'\setminus\{0\}$. Let $\beta$ and $\beta'$ be the frames of $D$ and $D'$ at vertex flags, and $\beta'=\beta M$. If $M\colon S\to\GL_{d-1}(\R)$ is null, then $D\sim D'$ for $h$.
In particular $D\sim D'$ if $M$ is a positive multiple of $1$, and if $S=\R^n$ this holds for all $D$ and $D'$."

PRINTED (Step 12.i): "Let $\Sigma_1$ be a refinement of a fan $\Sigma$ with one table in $V^*$, let $p$ and $p'$ be strictly convex functions on $\Sigma$ and on $\Sigma_1$, and let $r$ be a common ray, given by a tame form $r$ on $V$ with $p(r)>0$ and
$p'(r)>0$. The forms of $p$ on the cells of $\Sigma$ are vectors $p_G\in V$. Let $D$ be the cone over the $p_G$ with $r\in G\in\Sigma$, and $D'$ the cone over the $p'_G$ with $r\in G\in\Sigma_1$. Then $D$ and $D'$ are body cones, and $D\sim D'$ for the form $r$."

THE DEFINITIONS. "Tame" is membership in `CsF S`: continuous on S, with a semialgebraic graph over the real algebraic numbers. A tame homotopy has its entries in `CsG S`, the same for functions on [0,1] × S. `SAlg S`: S is semialgebraic over the real algebraic numbers.
`IsBodyCone`, `IsSlab`, `IsFan`, `IsStrictlyConvex`, `IsRefinement`, `IsVertexFlag`, `frame`, `IsNull` say in full what the definitions of the paper in Section 12 say. V is ℝⁿ, and V* is ℝⁿ too, by the standard product. `IsVertexFlag` has the text of the definition of
`MarkedFacets/Challenge.lean`; it is repeated here because this file imports only modules of `Library/`.

FROM THE LIBRARY: `flag_slab` (a body and the simplex of a vertex flag), `slab_fr` (frames that differ by elementary matrices), `ep_null` (a null matrix map is a product of elementary matrices), `slabRnD` (S = ℝⁿ), `slab_rf` (a fan and a refinement, normalized at the ray), `fam_of` (the
forms of the facets of a body are tame).

NEW HERE: `fam_of_body`, `body_of_fam` (body cones in the words of the paper are the bodies of the library); `end_body` (the ends of a slab are body cones); `slab_words` (a slab of the library is a slab in the words of the paper); `slab_scale` (the normalization of Step 12.i);
`matrix_unique`, `frame_matrix` (the matrix M); and the two steps `slabs_from_frames`, `slabs_from_refinements`. No cited theorem.

The reader saw the Lean statements without their proofs and compared them with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `slabs_from_frames` SAME, `slabs_from_refinements` SAME.
-/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MarkedFacets.SlabSteps

open PT4.Dm (EV Pol)
open PT4.Jc (FunCls CD CDT SAlg)
open PT4.Jf (CsF CsG csF_eq csG_eq cd_cls)
open PT4.Jl (CV Fam Slab SlabD Fc Ft fam_of cls_zero cls_one cls_sub up up_dot up_eta up_smul up_inj T0 T0_up Tb Tb_up Te Tb_dot pol_lin pol_scale zero_of pol_pos)
open PT4.Ca (InS TFan PLf SC Rf Wl Jp)

/-! ## The words of the paper -/

section words
variable {S V V' : Type} {n : ℕ}

/-- `Z` names a face of the cone over the vectors `g`: a linear form is `0` on the vectors of `Z` and positive on the others. -/
def IsFaceOf (g : V → Fin n → ℝ) (Z : Set V) : Prop := ∃ q : Fin n → ℝ, (∀ v ∈ Z, q ⬝ᵥ g v = 0) ∧ ∀ v, v ∉ Z → 0 < q ⬝ᵥ g v

/-- A *body cone* `D` over the parameter set `S`, with the functions of the class `C` as coordinates and with the face list `L`: the cones have interior points (the vectors span the space), they are pointed (the empty set is a face),
there is one vector on each extreme ray (each single vector is a face), and the list of the faces is `L` for all `y`. -/
structure IsBodyCone (C : Set (S → ℝ)) (L : Set (Set V)) (D : S → V → Fin n → ℝ) : Prop where
  tame : ∀ v a, (fun y => D y v a) ∈ C
  full : ∀ y, Submodule.span ℝ (Set.range (D y)) = ⊤
  pointed : ∅ ∈ L
  rays : ∀ v, {v} ∈ L
  faces : ∀ y Z, Z ∈ L ↔ IsFaceOf (D y) Z

/-- The vector `x`, scaled to the value `1` of the form `h`. -/
noncomputable def scale (h x : Fin n → ℝ) : Fin n → ℝ := (h ⬝ᵥ x)⁻¹ • x

/-- `D ∼ D'` for the form `h`: there is a *slab* from `D` to `D'`. Its vertices are the points `(t y w, x y w)` of `[0,1] × {h = 1}`, with coordinates in the class `C`. They are the vertices of `n`-polytopes with one face list `K`
(the points lie in the hyperplane `h = 1`, which does not contain `0`, so faces are given by linear forms, and the polytope has dimension `n` if and only if the vectors `(t, x)` span `ℝ^(n+1)`).
The vertices with `t = 0` are the points of the rays of `D` on `h = 1`, and those with `t = 1` are the points of the rays of `D'` on `h = 1`, each of them once. -/
def IsSlab (C : Set (S → ℝ)) (h : S → Fin n → ℝ) (D : S → V → Fin n → ℝ) (D' : S → V' → Fin n → ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (t : S → W → ℝ) (x : S → W → Fin n → ℝ) (K : Set (Set W)) (e : V → W) (e' : V' → W),
    IsBodyCone C K (fun y w => (Fin.cons (t y w) (x y w) : Fin (n + 1) → ℝ)) ∧
    (∀ y w, 0 ≤ t y w ∧ t y w ≤ 1 ∧ h y ⬝ᵥ x y w = 1) ∧
    Function.Injective e ∧ Function.Injective e' ∧
    (∀ y w, t y w = 0 ↔ ∃ v, w = e v) ∧ (∀ y w, t y w = 1 ↔ ∃ v, w = e' v) ∧
    (∀ y v, x y (e v) = scale (h y) (D y v)) ∧ ∀ y v, x y (e' v) = scale (h y) (D' y v)

/-- `(v 0, …, v (d-1))` is a vertex flag for the face list `L`: there are faces `φ 0 ⊂ … ⊂ φ (d-1)`, the last one is the whole cone, `v i` is in `φ i`, and `v i` is not in `φ (i-1)`. -/
def IsVertexFlag {d : ℕ} (L : Set (Set V)) (v : Fin d → V) : Prop :=
  ∃ φ : Fin d → Set V, (∀ i, φ i ∈ L) ∧ (∀ i k, i < k → φ i ⊂ φ k) ∧ (∀ i : Fin d, (i : ℕ) + 1 = d → φ i = Set.univ) ∧ (∀ i, v i ∈ φ i) ∧
    ∀ i k : Fin d, (i : ℕ) + 1 = k → v k ∉ φ i

/-- The *frame* `(v_1 - v_0, …, v_(d-1) - v_0)` of `D` at a vertex flag, the vectors scaled to `h = 1`; here `d = m + 1`. -/
noncomputable def frame {m : ℕ} (h : S → Fin (m + 1) → ℝ) (D : S → V → Fin (m + 1) → ℝ) (v : Fin (m + 1) → V) (y : S) (j : Fin m) : Fin (m + 1) → ℝ :=
  scale (h y) (D y (v j.succ)) - scale (h y) (D y (v 0))

/-- The matrix map `M` is *null*: a homotopy in `GL_m(ℝ)` with entries in the class `G` joins it to one constant matrix. -/
def IsNull {m : ℕ} (G : Set (I × S → ℝ)) (M : S → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ (K : Matrix (Fin m) (Fin m) ℝ) (H : I × S → Matrix (Fin m) (Fin m) ℝ), (∀ i j, (fun x => H x i j) ∈ G) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = M y

/-- `x` is in the cone over the vectors `v w`, `w ∈ A`. -/
def InCone {W : Type} [Fintype W] (v : W → Fin n → ℝ) (A : Finset W) (x : Fin n → ℝ) : Prop := ∃ b : W → ℝ, (∀ w, 0 ≤ b w) ∧ (∀ w, b w ≠ 0 → w ∈ A) ∧ x = ∑ w, b w • v w

/-- A *fan with one table*: complete fans with the generators `v y w` of the rays and with one list `Kf` of cells for all `y`. The cells are body cones and cover the space, and two cells meet in the common face over the common rays. -/
structure IsFan {W : Type} [Fintype W] [DecidableEq W] (C : Set (S → ℝ)) (v : S → W → Fin n → ℝ) (Kf : Finset (Finset W)) : Prop where
  cell : ∀ A ∈ Kf, ∃ L, IsBodyCone C L fun y (w : {w // w ∈ A}) => v y w.1
  cover : ∀ y x, ∃ A ∈ Kf, InCone (v y) A x
  face : ∀ y, ∀ A ∈ Kf, ∀ A' ∈ Kf, IsFaceOf (fun w : {w // w ∈ A} => v y w.1) {w | w.1 ∈ A'}
  meet : ∀ y, ∀ A ∈ Kf, ∀ A' ∈ Kf, ∀ x, InCone (v y) A x → InCone (v y) A' x → InCone (v y) (A ∩ A') x

/-- `p` is a *strictly convex* piecewise linear function on the fan, `p y A` is its form on the cell `A`: the forms have coordinates in the class `C`, they agree on common rays, and the bend is positive at each wall, that is, if the common
rays of the cells `A` and `A'` span a hyperplane, then `p_(A') - p_A` is positive at the rays of `A'` that are not in `A`. -/
structure IsStrictlyConvex {W : Type} [Fintype W] [DecidableEq W] (C : Set (S → ℝ)) (v : S → W → Fin n → ℝ) (Kf : Finset (Finset W)) (p : S → Finset W → Fin n → ℝ) : Prop where
  tame : ∀ A ∈ Kf, ∀ a, (fun y => p y A a) ∈ C
  agree : ∀ y, ∀ A ∈ Kf, ∀ A' ∈ Kf, ∀ w ∈ A, w ∈ A' → p y A ⬝ᵥ v y w = p y A' ⬝ᵥ v y w
  bend : ∀ y, ∀ A ∈ Kf, ∀ A' ∈ Kf, A ≠ A' → finrank ℝ (Submodule.span ℝ (v y '' {w | w ∈ A ∧ w ∈ A'})) + 1 = n → ∀ w ∈ A', w ∉ A → 0 < (p y A' - p y A) ⬝ᵥ v y w

/-- The fan `(v', K₁)` is a *refinement* of the fan `(v, Kf)`: each new cell lies in an old cell, whose name is the same for all `y`. -/
def IsRefinement {W W' : Type} [Fintype W] (v : S → W → Fin n → ℝ) (Kf : Finset (Finset W)) (v' : S → W' → Fin n → ℝ) (K₁ : Finset (Finset W')) : Prop :=
  ∀ A' ∈ K₁, ∃ A ∈ Kf, ∀ y, ∀ w' ∈ A', InCone (v y) A (v' y w')

end words

/-! ## Body cones and the bodies of the library -/

section bodies
variable {S : Type} {C : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {n : ℕ}

/-- The faces of a family with one incidence table are the same for all parameters. Hand proof: a set is a face if and only if it is the set of generators on which a set of facet forms is 0, and this is read from the table. -/
theorem fam_lat {m : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : S → W → EV m} {l : S → Φ → EV m} {Z : Φ → W → Prop} (P : Fam C x l Z) (y z : S) (A : Set W) : Fc (x y) A ↔ Fc (x z) A := by
  have a : ∀ y, Fc (x y) A ↔ ∃ T : Set Φ, A = {v | ∀ f ∈ T, l y f ⬝ᵥ x y v = 0} := fun y => PT4.Noc.fc_tab (P.pol y) A
  rw [a, a]
  simp only [P.tab]

/-- A body of the library is a body cone. -/
theorem body_of_fam [Nonempty S] {W Φ : Type} [Fintype W] [Fintype Φ] [Nonempty W] {x : S → W → EV n} {l : S → Φ → EV n} {Z : Φ → W → Prop} (P : Fam C x l Z) : ∃ L, IsBodyCone C L x := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  refine ⟨{A | Fc (x y0) A}, fun w a => P.xr w a, fun y => PT4.Cg.span_top fun q hq => zero_of (P.pol y) (Classical.arbitrary W) hq, ?_, fun w => ?_, fun y A => fam_lat P y0 y A⟩
  · obtain ⟨q, hq⟩ := (P.pol y0).pos
    exact ⟨q, fun v hv => hv.elim, fun v _ => hq v⟩
  · refine (PT4.Noc.fc_tab (P.pol y0) _).2 ⟨{f | l y0 f ⬝ᵥ x y0 w = 0}, Set.ext fun v => ⟨?_, fun hv => ?_⟩⟩
    · rintro rfl f hf; exact hf
    · obtain ⟨c, hc⟩ := (P.pol y0).kv w (x y0 v) fun f hf => hv f hf
      exact (P.pol y0).iv w v c hc

/-- A body cone is a body of the library: the forms of the facets are in the class too. -/
theorem fam_of_body (hC : FunCls C) (hn : 2 ≤ n) {L : Set (Set V)} {D : S → V → EV n} (B : IsBodyCone C L D) :
    ∃ (Φ : Type) (_ : Fintype Φ) (l : S → Φ → EV n) (Z : Φ → V → Prop), Fam C D l Z ∧ ∀ _y : S, ∀ A ∈ L, ∃ T : Set Φ, ∀ w, w ∈ A ↔ PT4.NocE.On Z T w := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have : Finite (Ft L) := Subtype.finite
  let _i : Fintype (Ft L) := Fintype.ofFinite _
  obtain ⟨l, P⟩ := fam_of hC (L := L) (x := D) (fun v a => B.tame v a) (fun y => ⟨B.full y, by
      obtain ⟨q, -, h⟩ := (B.faces y _).1 B.pointed
      exact ⟨PT4.Dm.vd q, fun i => h i (Set.notMem_empty i)⟩, fun i => by
      obtain ⟨q, a, b⟩ := (B.faces y _).1 (B.rays i)
      exact ⟨PT4.Dm.vd q, a i rfl, fun j hj => b j hj⟩⟩) fun y Z => (B.faces y Z).symm
  refine ⟨_, inferInstance, l, _, P, fun y A hA => ?_⟩
  obtain ⟨T, hT⟩ := (PT4.Noc.fc_tab (P.pol y) A).1 ((B.faces y A).1 hA)
  refine ⟨T, fun w => ?_⟩
  rw [hT]
  exact forall₂_congr fun f _ => P.tab y f w

/-- A body cone has a generator. Hand proof: without one the span is 0, but it is ℝⁿ with n ≥ 1. -/
theorem body_ne [Nonempty S] (hn : 1 ≤ n) {L : Set (Set V)} {D : S → V → EV n} (B : IsBodyCone C L D) : Nonempty V := by
  by_contra q
  rw [not_nonempty_iff] at q
  have h := B.full (Classical.arbitrary S)
  rw [Set.range_eq_empty, Submodule.span_empty] at h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact bot_ne_top h

/-- one large factor for finitely many conditions -/
theorem large {W : Type} [Finite W] (a b : W → ℝ) : ∃ N : ℝ, ∀ w, 0 < a w → 0 < N * a w + b w := by
  have : ∀ᶠ N : ℝ in Filter.atTop, ∀ w, 0 < a w → 0 < N * a w + b w := Filter.eventually_all.2 fun w => by
    by_cases h : 0 < a w
    · filter_upwards [Filter.eventually_gt_atTop (-(b w) / a w)] with N hN _
      rw [div_lt_iff₀ h] at hN; linarith
    · exact Filter.Eventually.of_forall fun _ q => absurd q h
  exact this.exists

/-- The end of a slab is a body cone. -/
theorem end_body [Nonempty S] [Nonempty V] {h : S → EV n} {D : S → V → EV n} {D' : S → V' → EV n} (H : Slab C h D D') : ∃ L, IsBodyCone C L D := by
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := H
  have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
  obtain ⟨K, B⟩ := body_of_fam Q.fam
  have key : ∀ y A, IsFaceOf (D y) A ↔ e '' A ∈ K := fun y A => by
    refine Iff.trans ⟨?_, ?_⟩ (B.faces y _).symm
    · rintro ⟨q, a, b⟩
      obtain ⟨N, hN⟩ := large (fun w => x y w 0) fun w => q ⬝ᵥ Fin.tail (x y w)
      refine ⟨up N q, ?_, fun w hw => ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        rw [Q.x0, up_dot, mul_zero, zero_add]; exact a v hv
      · by_cases c : ∃ v, w = e v
        · obtain ⟨v, rfl⟩ := c
          rw [Q.x0, up_dot, mul_zero, zero_add]; exact b v fun hv => hw ⟨v, hv, rfl⟩
        · have p : 0 < x y w 0 := by
            have := pol_pos (Q.fam.pol y) (f := f0) (v := w) fun z => c ((Q.z0 w).1 ((Q.fam.tab y _ _).1 z))
            rw [Q.l0, ← up_eta (x y w), up_dot] at this; simpa using this
          have := hN w p
          rw [← up_eta (x y w), up_dot]; exact this
    · rintro ⟨q, a, b⟩
      have ev : ∀ v, Fin.tail q ⬝ᵥ D y v = q ⬝ᵥ x y (e v) := fun v => by
        rw [Q.x0]; conv_rhs => rw [← up_eta q, up_dot, mul_zero, zero_add]
      refine ⟨Fin.tail q, fun v hv => by rw [ev]; exact a _ ⟨v, hv, rfl⟩, fun v hv => by
        rw [ev]; exact b _ fun ⟨u, hu, k⟩ => hv (Q.i0 k ▸ hu)⟩
  refine ⟨{A | e '' A ∈ K}, fun v a => ?_, fun y => PT4.Cg.span_top fun u hu => ?_, ?_, fun v => ?_, fun y A => (key y A).symm⟩
  · have := Q.fam.xr (e v) a.succ
    simp only [Q.x0] at this; simpa [up] using this
  · obtain ⟨c, hc⟩ := (Q.fam.pol y).kf f0 (up 0 u) fun w hw => by
      obtain ⟨v, rfl⟩ := (Q.z0 w).1 ((Q.fam.tab y _ _).1 hw)
      rw [Q.x0, up_dot, hu, mul_zero, zero_add]
    rw [Q.l0, up_smul] at hc
    rw [(up_inj hc).2, smul_zero]
  · show e '' ∅ ∈ K
    rw [Set.image_empty]; exact B.pointed
  · show e '' {v} ∈ K
    rw [Set.image_singleton]; exact B.rays _

/-- A slab of the library is a slab in the words of the paper. -/
theorem slab_words [Nonempty S] [Nonempty V] (hC : FunCls C) {h : S → EV n} (hh : CV C h) {D : S → V → EV n} {D' : S → V' → EV n} (H : Slab C h D D') : IsSlab C h D D' := by
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := H
  have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
  have v0 : ∀ y w, l y f0 ⬝ᵥ x y w = x y w 0 := fun y w => by
    rw [Q.l0]; conv_lhs => rw [← up_eta (x y w), up_dot, one_mul, zero_dotProduct, add_zero]
  have v1 : ∀ y w, l y f1 ⬝ᵥ x y w = h y ⬝ᵥ Fin.tail (x y w) - x y w 0 := fun y w => by
    rw [Q.l1]; conv_lhs => rw [← up_eta (x y w), up_dot]
    ring
  have n0 : ∀ y w, 0 ≤ x y w 0 := fun y w => v0 y w ▸ (Q.fam.pol y).nn f0 w
  have n1 : ∀ y w, x y w 0 ≤ h y ⬝ᵥ Fin.tail (x y w) := fun y w => sub_nonneg.1 (v1 y w ▸ (Q.fam.pol y).nn f1 w)
  have z0 : ∀ y w, x y w 0 = 0 ↔ ∃ v, w = e v := fun y w => by rw [← v0, Q.fam.tab, Q.z0]
  have z1 : ∀ y w, x y w 0 = h y ⬝ᵥ Fin.tail (x y w) ↔ ∃ v, w = e' v := fun y w => by rw [← Q.z1, ← Q.fam.tab y, v1, sub_eq_zero, eq_comm]
  have hp : ∀ y w, 0 < h y ⬝ᵥ Fin.tail (x y w) := fun y w => by
    refine lt_of_le_of_ne ((n0 y w).trans (n1 y w)) fun q => ?_
    have a : x y w 0 = 0 := le_antisymm (q ▸ n1 y w) (n0 y w)
    obtain ⟨v, hv⟩ := (z1 y w).1 (a.trans q)
    exact Q.dj v (hv ▸ (Q.z0 w).2 ((z0 y w).1 a))
  have kr : ∀ w, (fun y => (h y ⬝ᵥ Fin.tail (x y w))⁻¹) ∈ C := fun w => hC.inv _ (CV.dot hC hh (CV.tail (Q.fam.xr w))) fun y => (hp y w).ne'
  have P1 : Fam C (fun y w => (h y ⬝ᵥ Fin.tail (x y w))⁻¹ • x y w) l Z :=
    ⟨fun y => by simpa using pol_scale (Q.fam.pol y) (fun w => inv_pos.2 (hp y w)) (a := fun _ => 1) fun _ => one_pos,
      fun y f w => by rw [dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right (inv_pos.2 (hp y w)).ne']; exact Q.fam.tab y f w, fun w => CV.smul hC (kr w) (Q.fam.xr w), Q.fam.lr⟩
  obtain ⟨K, B⟩ := body_of_fam P1
  have e0 : ∀ y v, Fin.tail (x y (e v)) = D y v := fun y v => by rw [Q.x0]; rfl
  have e1 : ∀ y v, Fin.tail (x y (e' v)) = D' y v := fun y v => by rw [Q.x1]; rfl
  refine ⟨W, inferInstance, fun y w => (h y ⬝ᵥ Fin.tail (x y w))⁻¹ * x y w 0, fun y w => scale (h y) (Fin.tail (x y w)), K, e, e', ?_, fun y w => ⟨mul_nonneg (inv_pos.2 (hp y w)).le (n0 y w), ?_, ?_⟩, Q.i0, Q.i1, fun y w => ?_, fun y w => ?_,
    fun y v => by simp only [e0], fun y v => by simp only [e1]⟩
  · convert B using 3 with y w
    conv_rhs => rw [← up_eta (x y w), up_smul]
    rfl
  · rw [inv_mul_le_iff₀ (hp y w), mul_one]; exact n1 y w
  · unfold scale; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (hp y w).ne']
  · rw [← z0 y w]
    exact mul_eq_zero.trans (or_iff_right (inv_pos.2 (hp y w)).ne')
  · rw [← z1 y w]
    exact inv_mul_eq_one₀ (hp y w).ne' |>.trans eq_comm

/-- A slab for the form `h` is, after a scaling, a slab for each positive multiple of `h` and for positive multiples of the two bodies. -/
theorem slab_scale (hC : FunCls C) {h : S → EV n} {D : S → V → EV n} {D' : S → V' → EV n} (H : Slab C h D D') {a s s' : S → ℝ} (aC : a ∈ C) (sC : s ∈ C) (sC' : s' ∈ C) (a0 : ∀ y, 0 < a y) (s0 : ∀ y, 0 < s y)
    (s0' : ∀ y, 0 < s' y) : Slab C (fun y => a y • h y) (fun y v => s y • D y v) fun y v => s' y • D' y v := by
  classical
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := H
  let κ : S → W → ℝ := fun y w => if Z f0 w then s y else s' y
  have κr : ∀ w, (fun y => κ y w) ∈ C := fun w => by
    by_cases q : Z f0 w
    · simpa [κ, q] using sC
    · simpa [κ, q] using sC'
  have κ0 : ∀ y w, 0 < κ y w := fun y w => by simp only [κ]; split_ifs; exacts [s0 y, s0' y]
  have hk : ∀ y, (a y)⁻¹ * (a y - (0 : EV n) ⬝ᵥ (0 : EV n)) = 1 := fun y => by rw [zero_dotProduct, sub_zero, inv_mul_cancel₀ (a0 y).ne']
  have dot : ∀ y p q, Tb (a y)⁻¹ (0 : EV n) 0 p ⬝ᵥ T0 (a y) 0 0 q = p ⬝ᵥ q := fun y p q => Tb_dot (hk y) p q
  have ai : (fun y => (a y)⁻¹) ∈ C := hC.inv _ aC fun y => (a0 y).ne'
  have ke : ∀ y v, κ y (e v) = s y := fun y v => ite_eq_left ((Q.z0 _).2 ⟨v, rfl⟩)
  have ke' : ∀ y v, κ y (e' v) = s' y := fun y v => ite_eq_right (Q.dj v)
  refine ⟨W, Φ, inferInstance, inferInstance, fun y w => κ y w • T0 (a y) 0 0 (x y w), fun y f => a y • Tb (a y)⁻¹ 0 0 (l y f), Z, e, e', f0, f1, ⟨⟨fun y => ?_, fun y f w => ?_, fun w => ?_, fun f => ?_⟩, fun y v => ?_, fun y v => ?_, fun y => ?_, fun y => ?_,
    Q.z0, Q.z1, Q.ne, Q.dj, Q.i0, Q.i1⟩⟩
  · exact pol_scale (pol_lin (Q.fam.pol y) (Te (a y) (a y)⁻¹ 0 0 (hk y)) (Tb (a y)⁻¹ 0 0) (Tb_dot (hk y))) (κ0 y) fun _ => a0 y
  · rw [smul_dotProduct, dotProduct_smul, dot, smul_eq_mul, smul_eq_mul, mul_eq_zero, or_iff_right (a0 y).ne', mul_eq_zero, or_iff_right (κ0 y w).ne']
    exact Q.fam.tab y f w
  · exact CV.smul hC (κr w) (CV.T0 hC aC (CV.zero hC) (CV.zero hC) (Q.fam.xr w))
  · exact CV.smul hC aC (CV.Tb hC ai (CV.zero hC) (CV.zero hC) (Q.fam.lr f))
  · simp only [ke, Q.x0, T0_up, up_smul, mul_zero, zero_dotProduct, add_zero, zero_smul]
  · simp only [ke', Q.x1, T0_up, up_smul, zero_dotProduct, add_zero, smul_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  · simp only [Q.l0, Tb_up, up_smul, dotProduct_zero, sub_zero, smul_zero, mul_one, mul_inv_cancel₀ (a0 y).ne']
  · simp only [Q.l1, Tb_up, up_smul, dotProduct_zero, sub_zero, smul_zero]
    congr 1; field_simp [(a0 y).ne']

/-- A test of the definition of a slab: if `h` is `0` at a vector of `D'`, there is no slab to `D'` for `h`. So `h > 0` cannot be replaced by `h ≥ 0` in the two steps below. -/
theorem no_slab {h : S → EV n} {D : S → V → EV n} {D' : S → V' → EV n} {y : S} {v : V'} (hz : h y ⬝ᵥ D' y v = 0) : ¬ IsSlab C h D D' := by
  rintro ⟨W, _, t, x, K, e, e', -, hx, -, -, -, -, -, e1⟩
  have := (hx y (e' v)).2.2
  rw [e1, scale, dotProduct_smul, hz, smul_zero] at this
  exact zero_ne_one this

end bodies

/-! ## Vertex flags and frames -/

section frames
variable {S : Type} {C : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {m : ℕ}

/-- A vertex flag in the words of the paper is a corner in the words of the library. -/
theorem corner_of_flag {L : Set (Set V)} (h0 : ∅ ∈ L) {v : Fin (m + 1) → V} (H : IsVertexFlag L v) : PT4.Mx.CrnX L v := by
  obtain ⟨φ, a, b, -, c, d⟩ := H
  have mono : ∀ i k : Fin (m + 1), i ≤ k → φ i ⊆ φ k := fun i k h => h.eq_or_lt.elim (fun e => e ▸ subset_rfl) fun h => (b i k h).1
  refine ⟨Fin.cases ∅ fun i => φ i.castSucc, fun i => ?_, fun i => ?_, fun i k h => ?_⟩
  · refine Fin.cases h0 (fun i => ?_) i; exact a _
  · refine Fin.cases (by simp) (fun i => ?_) i; exact d i.castSucc i.succ (by simp)
  · induction k using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero i)
    | succ k =>
      have hk : i ≤ k.castSucc := Fin.le_castSucc_iff.2 h
      refine ⟨?_, mono _ _ hk (c i)⟩
      induction i using Fin.cases with
      | zero => exact Set.empty_subset _
      | succ i => exact mono i.castSucc k.castSucc (Fin.castSucc_le_castSucc_iff.2 (Fin.succ_le_castSucc_iff.1 hk).le)

/-- The vectors of a vertex flag are a basis, and a slab joins the body to the simplex of the flag. -/
theorem flag_simplex [Nonempty S] (hC : FunCls C) (hm : 1 ≤ m) {L : Set (Set V)} {D : S → V → EV (m + 1)} (B : IsBodyCone C L D) {h : S → EV (m + 1)} (hh : CV C h) (h0 : ∀ y v, 0 < h y ⬝ᵥ D y v) {v : Fin (m + 1) → V} (fl : IsVertexFlag L v) :
    PT4.Jl.Good C h (fun y i => D y (v i)) ∧ Slab C h D fun y i => D y (v i) := by
  obtain ⟨Φ, _, l, Z, P, hL⟩ := fam_of_body hC (by omega) B
  obtain ⟨T, an, hv⟩ := PT4.De.crn_flag (Z := Z) (hL (Classical.arbitrary S)) (corner_of_flag B.pointed fl)
  exact PT4.De.flag_slab hC (by omega) hh P h0 an hv

/-- The matrix `M` with `β' = β M` is the relative frame matrix of the library. -/
theorem matrix_unique {h : S → EV (m + 1)} {T T' : S → Fin (m + 1) → EV (m + 1)} (G : PT4.Jl.Good C h T) {M : S → Matrix (Fin m) (Fin m) ℝ} (e : ∀ y j, PT4.De.cfD h T' y j = ∑ i, M y i j • PT4.De.cfD h T y i) : M = PT4.De.rfM h T T' := by
  funext y; ext i j
  have d : ∀ k, PT4.Jl.dl T y i.succ ⬝ᵥ PT4.De.cfD h T y k = if k = i then (h y ⬝ᵥ T y i.succ)⁻¹ else 0 := fun k => by
    unfold PT4.De.cfD PT4.Dma.C1.nr
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, G.dual, G.dual, ite_eq_right (Fin.succ_ne_zero i), smul_zero, sub_zero]
    by_cases r : k = i
    · subst r; simp
    · rw [ite_eq_right r, ite_eq_right fun z => r (Fin.succ_injective _ z).symm, smul_zero]
  show M y i j = (PT4.Jl.dl T y i.succ ⬝ᵥ PT4.De.cfD h T' y j) * (h y ⬝ᵥ T y i.succ)
  rw [e, dotProduct_sum]
  simp only [dotProduct_smul, d, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [inv_mul_cancel_right₀ (G.pos y _).ne']

end frames

/-! ## Step 12.h -/

section stepH
variable {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {m : ℕ}

/-- The tame functions on a semialgebraic set are closed under sums, products, inverses and roots. Hand proof: this is the library lemma for functions with a definable extension. -/
theorem cls (hS : SAlg S) : FunCls (CsF S) := by rw [csF_eq (PT4.Jx.sa_sec.1 hS)]; exact cd_cls S

/-- **The matrix `M` of Step 12.h.** PRINTED: "Let `β` and `β'` be the frames of `D` and `D'` at vertex flags, and `β' = βM`", with `M : S → GL_(d-1)(ℝ)`. Here `d = m + 1`, `m ≥ 1`.
There is exactly one such `M`; its entries are tame and its values are invertible. So the hypotheses of `slabs_from_frames` can be met for each pair of body cones with vertex flags.

HAND PROOF. The vectors of a vertex flag are a basis `T_0, …, T_m` of `ℝ^d`. A vector of the frame `β'` is in `ker h`. Its coordinates in the basis `T_i / h(T_i)` have the sum `0`, so it is a combination of the `T_i / h(T_i) - T_0 / h(T_0)`, that is, of `β`. The coordinate `i ≥ 1` is the value of the dual vector of `T_i`, times `h(T_i)`;
so `M` is unique, and it is tame by Cramer's rule. `M` is invertible because `β'` is independent.

FIDELITY. The paper uses this without a statement. No difference. -/
theorem frame_matrix (hS : SAlg S) (ne : S.Nonempty) (hm : 1 ≤ m) {L : Set (Set V)} {L' : Set (Set V')} {D : S → V → Fin (m + 1) → ℝ} {D' : S → V' → Fin (m + 1) → ℝ} (B : IsBodyCone (CsF S) L D) (B' : IsBodyCone (CsF S) L' D')
    {h : S → Fin (m + 1) → ℝ} (hh : ∀ a, (fun y => h y a) ∈ CsF S) (h0 : ∀ y v, 0 < h y ⬝ᵥ D y v) (h0' : ∀ y v, 0 < h y ⬝ᵥ D' y v) {v : Fin (m + 1) → V} {v' : Fin (m + 1) → V'} (fl : IsVertexFlag L v) (fl' : IsVertexFlag L' v') :
    ∃ M : S → Matrix (Fin m) (Fin m) ℝ, (∀ y j, frame h D' v' y j = ∑ i, M y i j • frame h D v y i) ∧ (∀ i j, (fun y => M y i j) ∈ CsF S) ∧ (∀ y, (M y).det ≠ 0) ∧
      ∀ M' : S → Matrix (Fin m) (Fin m) ℝ, (∀ y j, frame h D' v' y j = ∑ i, M' y i j • frame h D v y i) → M' = M := by
  have : Nonempty S := ne.to_subtype
  have hC := cls hS
  obtain ⟨G, -⟩ := flag_simplex hC hm B hh h0 fl
  obtain ⟨G', -⟩ := flag_simplex hC hm B' hh h0' fl'
  exact ⟨_, fun y j => congrFun (congrFun (PT4.De.rfM_e G G') y) j, PT4.De.rfM_c hC hh G G', PT4.De.rfM_det G G', fun M' e => matrix_unique G e⟩

/-- **Step 12.h (slabs from frames).** PRINTED: "Let `h > 0` on `D∖{0}` and on `D'∖{0}`. Let `β` and `β'` be the frames of `D` and `D'` at vertex flags, and `β' = βM`. If `M : S → GL_(d-1)(ℝ)` is null, then `D ∼ D'` for `h`.
In particular `D ∼ D'` if `M` is a positive multiple of `1`, and if `S = ℝⁿ` this holds for all `D` and `D'`." Here `d = m + 1`.

HAND PROOF. (1) A vertex flag `v_0, …, v_m` of `D` gives a slab from `D` to the simplex of the vectors `D(v_i)`: first some simplex of a flag is reached by corner cuts, then its vectors are replaced one after the other, from the last one to the first one; each new vector is a combination of the present ones with a positive coefficient at the
vector that it replaces. The same holds for `D'`. (2) Let `M` be a product of matrices `1 + f E_ij`, of positive diagonal matrices and of permutation matrices, with tame entries. Then the simplices with the frames `β` and `βM` are joined by slabs: each factor is one or more replacements of one vector by a combination of this kind, or a scaling,
or a change of the names. At the end a shear along `ker h` moves the first vertex. (3) A null `M` is such a product: write `M = QR` by Gram and Schmidt. `R` is upper triangular with a positive diagonal. The homotopy of `Q` is divided into finitely many small steps; each quotient of two consecutive maps is near `1`, so elimination factors it;
the first map is constant. (4) If `M = α1` with `α > 0`, then `M` is a positive diagonal matrix, and it is tame because it is the matrix of `frame_matrix`. (5) If `S = ℝⁿ`, take any vertex flags; `M(ty)` joins `M` to a constant. Slabs can be reversed and joined: `D ∼ T ∼ T' ∼ D'`.

FIDELITY. The three sentences are the three conclusions. `h > 0` on the cones without `0` is `h > 0` on the generators. In the second conclusion the factor `α` may depend on `y`. The third conclusion has no flag and no matrix: it is for all body cones `D` and `D'` on which `h` is positive.
Wider than the print: `d ≥ 3` (print: `d ≥ 4`), and `S` is any non-empty semialgebraic set (print: also closed). `M` is a map to all matrices; it has invertible values by `frame_matrix`.
Difference in the proof: the paper shows that the matrix `A` of a slab from `D` to a simplex is null; here the simplex is that of the flag, so no such matrix occurs. -/
theorem slabs_from_frames (hS : SAlg S) (ne : S.Nonempty) (hm : 2 ≤ m) {L : Set (Set V)} {L' : Set (Set V')} {D : S → V → Fin (m + 1) → ℝ} {D' : S → V' → Fin (m + 1) → ℝ} (B : IsBodyCone (CsF S) L D) (B' : IsBodyCone (CsF S) L' D')
    {h : S → Fin (m + 1) → ℝ} (hh : ∀ a, (fun y => h y a) ∈ CsF S) (h0 : ∀ y v, 0 < h y ⬝ᵥ D y v) (h0' : ∀ y v, 0 < h y ⬝ᵥ D' y v) :
    (∀ (v : Fin (m + 1) → V) (v' : Fin (m + 1) → V') (M : S → Matrix (Fin m) (Fin m) ℝ), IsVertexFlag L v → IsVertexFlag L' v' → (∀ y j, frame h D' v' y j = ∑ i, M y i j • frame h D v y i) →
      (IsNull (CsG S) M → IsSlab (CsF S) h D D') ∧ ((∀ y, ∃ α : ℝ, 0 < α ∧ M y = α • (1 : Matrix (Fin m) (Fin m) ℝ)) → IsSlab (CsF S) h D D')) ∧
    (S = Set.univ → IsSlab (CsF S) h D D') := by
  have : Nonempty S := ne.to_subtype
  have hC := cls hS
  have dn := PT4.Jx.sa_sec.1 hS
  have := body_ne (by omega) B
  refine ⟨fun v v' M fl fl' e => ?_, ?_⟩
  · obtain ⟨G, t⟩ := flag_simplex hC (by omega) B hh h0 fl
    obtain ⟨G', t'⟩ := flag_simplex hC (by omega) B' hh h0' fl'
    have fin : PT4.De.Ep (CsF S) M → IsSlab (CsF S) h D D' := fun E =>
      slab_words hC hh ((t.trans hC (by omega) hh (PT4.De.slab_fr hC (by omega) hh G G' E (funext fun y => funext fun j => e y j))).trans hC (by omega) hh (t'.symm hC hh))
    refine ⟨fun N => fin ?_, fun hα => fin ?_⟩
    · rw [csF_eq dn]
      have N' : PT4.Dma.C1.NullG (CsG S) M := N
      rw [csG_eq dn] at N'
      exact PT4.De.ep_null hm dn N'
    · have Mr : ∀ i j, (fun y => M y i j) ∈ CsF S := by rw [matrix_unique (T' := fun y i => D' y (v' i)) G e]; exact PT4.De.rfM_c hC hh G G'
      let i0 : Fin m := ⟨0, by omega⟩
      have a0 : ∀ y, 0 < M y i0 i0 := fun y => by
        obtain ⟨α, p, q⟩ := hα y; rw [q]; simpa using p
      have := (PT4.De.Ep.one (F := CsF S) (D := m)).dia (fun y _ => M y i0 i0) (fun _ => Mr i0 i0) fun y _ => a0 y
      convert this using 1
      funext y
      obtain ⟨α, p, q⟩ := hα y
      rw [q, Matrix.one_mul]
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  · rintro rfl
    have eC := csF_eq dn
    obtain ⟨Φ, _, l, Z, P, -⟩ := fam_of_body hC (by omega) B
    obtain ⟨Φ', _, l', Z', P', -⟩ := fam_of_body hC (by omega) B'
    refine slab_words hC hh ?_
    have hh' : CV (CsF (Set.univ : Set (ν → ℝ))) h := hh
    rw [eC] at P P' hh' ⊢
    exact PT4.De.slabRnD hm ν V V' D D' h ⟨Φ, inferInstance, l, Z, P⟩ ⟨Φ', inferInstance, l', Z', P'⟩ hh' h0 h0'

end stepH

/-! ## Step 12.i -/

section stepI
variable {ν : Type} [Fintype ν] {S : Set (ν → ℝ)} {n : ℕ} {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- A fan with one table in the words of the paper is such a fan in the library. Hand proof: by `fam_of_body` the facet forms of each cell are tame; the cover and the common faces are the same conditions. -/
theorem fan_lib {S : Type} {C : Set (S → ℝ)} (hC : FunCls C) (hn : 2 ≤ n) {v : S → W → EV n} {K : Finset (Finset W)} (T : IsFan C v K) : TFan C v K where
  cell A hA := by
    obtain ⟨L, B⟩ := T.cell A hA
    obtain ⟨Φ, i, l, Z, P, -⟩ := fam_of_body hC hn B
    exact ⟨Φ, i, l, Z, P⟩
  cov := T.cover
  fac y A hA A' hA' := by
    obtain ⟨q, a, b⟩ := T.face y A hA A' hA'
    refine ⟨q, fun w hw => ?_⟩
    by_cases k : w ∈ A'
    · have := a ⟨w, hw⟩ k
      exact ⟨this.ge, fun _ => k, fun _ => this⟩
    · have := b ⟨w, hw⟩ k
      exact ⟨this.le, fun z => absurd z this.ne', fun z => absurd z k⟩
  ftf := T.meet

/-- the forms of a strictly convex function, multiplied by a positive function -/
theorem convex_lib {S : Type} {C : Set (S → ℝ)} (hC : FunCls C) {v : S → W → EV n} {K : Finset (Finset W)} {p : S → Finset W → EV n} (P : IsStrictlyConvex C v K p) {c : S → ℝ} (cC : c ∈ C) (c0 : ∀ y, 0 < c y) :
    PLf C v K (fun y A => c y • p y A) ∧ SC v K fun y A => c y • p y A := by
  refine ⟨⟨fun A hA => CV.smul hC cC (P.tame A hA), fun y A hA A' hA' w hw hw' => ?_⟩, fun y A A' ⟨hA, hA', ne, rk⟩ w hw hw' => ?_⟩
  · rw [smul_dotProduct, smul_dotProduct, P.agree y A hA A' hA' w hw hw']
  · show 0 < (c y • p y A' - c y • p y A) ⬝ᵥ v y w
    rw [← smul_sub, smul_dotProduct]
    exact mul_pos (c0 y) (P.bend y A hA A' hA' ne rk w hw hw')

/-- **Step 12.i (slabs from refinements).** PRINTED: "Let `Σ₁` be a refinement of a fan `Σ` with one table in `V*`, let `p` and `p'` be strictly convex functions on `Σ` and on `Σ₁`, and let `r` be a common ray, given by a tame form `r` on `V` with `p(r) > 0` and `p'(r) > 0`. The forms of `p` on the cells of `Σ` are vectors `p_G ∈ V`.
Let `D` be the cone over the `p_G` with `r ∈ G ∈ Σ`, and `D'` the cone over the `p'_G` with `r ∈ G ∈ Σ₁`. Then `D` and `D'` are body cones, and `D ∼ D'` for the form `r`."

HAND PROOF. Let `b` and `b'` be the names of the ray in the two fans, `r = a v_b = a' v'_(b')`. The factor `a = (r·r)/(r·v_b)` is tame. (1) Normalization: divide `p` and `p'` by the positive tame functions `p(v_b)` and `p'(v_b)`. The functions stay strictly convex, and now both have the value `1` at `v_b`. (2) The normalized case. Take the points
`(0, p_G)` and `(1, p'_G)` in `ℝ × V`, and the forms: the two ends, and for each new ray `w` in a cell with `r` the form `(β - α, α v_b - w)`, where `α` and `β` are the values of the two functions at `w`. Its values are `α - p_G·w` at the first points and `β - p'_G·w` at the second ones; both are `≥ 0`, because a strictly convex function is the greatest of its forms,
and they are `0` exactly for the cells that contain `w`, so the table does not depend on `y`. By Farkas' lemma each form that is `≥ 0` at all these points is a combination of these forms with coefficients `≥ 0`. So this is a slab for the form `v_b`. (3) Back: the linear map `(s, x) ↦ (as, x)` and positive factors at the generators of the two ends give a slab for the form
`r = a v_b` between the original vectors `p_G` and `p'_G`. (4) The end of a slab is a body cone: a form of a face of the end, plus a large multiple of the form of the end, is a form of the same face of the slab, and conversely a form of the slab restricts to its end. So the face list of the end does not depend on `y`; and the end spans `V`, because it is a facet.

FIDELITY. All conclusions of the print are here; `p_G` for `r ∈ G` are the generators of `D`, each on its own extreme ray. `b` and `b'` name the ray `r` in the two fans. `p(r) > 0` is stated for the form of each cell that contains the ray; these forms have one value there. There is no normalization in the hypotheses.
Weaker hypothesis than in the print: `IsRefinement` asks only that each new cell lies in an old cell whose name does not depend on `y`; the print asks for the smallest old cone of each new cone. For a cell the smallest old cone is a cell, so the printed notion implies this one.
Wider than the print: every dimension `n ≥ 2` (print: `n = d ≥ 4`), and `S` is any non-empty semialgebraic set (print: also closed). Difference in the proof: the paper lists the faces of the convex hull of the two ends; here the forms of the facets are written down. -/
theorem slabs_from_refinements (hS : SAlg S) (ne : S.Nonempty) (hn : 2 ≤ n) {v : S → W → Fin n → ℝ} {K : Finset (Finset W)} {v' : S → W' → Fin n → ℝ} {K₁ : Finset (Finset W')} (T : IsFan (CsF S) v K) (T' : IsFan (CsF S) v' K₁)
    (R : IsRefinement v K v' K₁) {p : S → Finset W → Fin n → ℝ} {p' : S → Finset W' → Fin n → ℝ} (P : IsStrictlyConvex (CsF S) v K p) (P' : IsStrictlyConvex (CsF S) v' K₁ p')
    {r : S → Fin n → ℝ} (hr : ∀ a, (fun y => r y a) ∈ CsF S) {b : W} {b' : W'} (hb : ∃ G ∈ K, b ∈ G) (hb' : ∃ G ∈ K₁, b' ∈ G) (rb : ∀ y, ∃ a : ℝ, 0 < a ∧ r y = a • v y b) (rb' : ∀ y, ∃ a : ℝ, 0 < a ∧ r y = a • v' y b')
    (pr : ∀ y, ∀ G ∈ K, b ∈ G → 0 < p y G ⬝ᵥ r y) (pr' : ∀ y, ∀ G ∈ K₁, b' ∈ G → 0 < p' y G ⬝ᵥ r y) :
    (∃ L, IsBodyCone (CsF S) L fun y (G : {G // G ∈ K ∧ b ∈ G}) => p y G.1) ∧ (∃ L, IsBodyCone (CsF S) L fun y (G : {G // G ∈ K₁ ∧ b' ∈ G}) => p' y G.1) ∧
      IsSlab (CsF S) r (fun y (G : {G // G ∈ K ∧ b ∈ G}) => p y G.1) fun y (G : {G // G ∈ K₁ ∧ b' ∈ G}) => p' y G.1 := by
  classical
  have : Nonempty S := ne.to_subtype
  have hC := cls hS
  obtain ⟨A0, hA0, bA⟩ := hb
  obtain ⟨B0, hB0, bB⟩ := hb'
  choose a a0 ae using rb
  choose a' a0' ae' using rb'
  have rr : CV (CsF S) r := hr
  have vr : CV (CsF S) fun y => v y b := (fan_lib hC hn T).xF hA0 bA
  -- the factor of the ray is in the class
  have rne : ∀ y, r y ≠ 0 := fun y q => by
    have := pr y A0 hA0 bA; rw [q, dotProduct_zero] at this; exact this.false
  have rs : ∀ y, 0 < r y ⬝ᵥ r y := fun y => lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun q => rne y (dotProduct_self_eq_zero.1 q.symm)
  have ra : ∀ y, r y ⬝ᵥ r y = a y * (r y ⬝ᵥ v y b) := fun y => by
    conv_lhs => rw [ae y, dotProduct_smul, smul_eq_mul, ← ae y]
  have rv : ∀ y, 0 < r y ⬝ᵥ v y b := fun y => pos_of_mul_pos_right (ra y ▸ rs y) (a0 y).le
  have aC : a ∈ CsF S := by
    have : a = fun y => (r y ⬝ᵥ r y) * (r y ⬝ᵥ v y b)⁻¹ := funext fun y => by rw [ra, mul_inv_cancel_right₀ (rv y).ne']
    rw [this]; exact hC.mul _ (CV.dot hC rr rr) _ (hC.inv _ (CV.dot hC rr vr) fun y => (rv y).ne')
  have ve : ∀ y, v y b = (a y)⁻¹ • r y := fun y => by rw [ae y, smul_smul, inv_mul_cancel₀ (a0 y).ne', one_smul]
  have ve' : ∀ y, v' y b' = (a' y)⁻¹ • r y := fun y => by rw [ae' y, smul_smul, inv_mul_cancel₀ (a0' y).ne', one_smul]
  -- the values at the ray
  let c : S → ℝ := fun y => p y A0 ⬝ᵥ v y b
  let c' : S → ℝ := fun y => p' y B0 ⬝ᵥ v y b
  have c0 : ∀ y, 0 < c y := fun y => by
    show 0 < p y A0 ⬝ᵥ v y b
    rw [ve, dotProduct_smul]; exact mul_pos (inv_pos.2 (a0 y)) (pr y A0 hA0 bA)
  have c0' : ∀ y, 0 < c' y := fun y => by
    show 0 < p' y B0 ⬝ᵥ v y b
    rw [ve, dotProduct_smul]; exact mul_pos (inv_pos.2 (a0 y)) (pr' y B0 hB0 bB)
  have cC : c ∈ CsF S := CV.dot hC (P.tame A0 hA0) vr
  have cC' : c' ∈ CsF S := CV.dot hC (P'.tame B0 hB0) vr
  obtain ⟨P1, G1⟩ := convex_lib hC P (hC.inv _ cC fun y => (c0 y).ne') fun y => inv_pos.2 (c0 y)
  obtain ⟨P2, G2⟩ := convex_lib hC P' (hC.inv _ cC' fun y => (c0' y).ne') fun y => inv_pos.2 (c0' y)
  let π : Finset W' → Finset W := fun A' => if q : A' ∈ K₁ then (R A' q).choose else ∅
  have R' : Rf v K v' K₁ π := fun A' q => by
    have e : π A' = (R A' q).choose := dite_eq_left q
    rw [e]; exact (R A' q).choose_spec
  have key := PT4.Cg.slab_rf (fan_lib hC hn T) P1 G1 (fan_lib hC hn T') P2 G2 R' hC hA0 bA (r' := b') ⟨B0, hB0, bB⟩ (t := fun y => (a' y)⁻¹ * a y) (fun y => mul_pos (inv_pos.2 (a0' y)) (a0 y))
    (fun y => by rw [ve', ae y, smul_smul]) (fun y A hA h => by
      rw [smul_dotProduct, smul_eq_mul, P.agree y A hA A0 hA0 b h bA]; exact inv_mul_cancel₀ (c0 y).ne') (k := fun _ => 1) (cls_one hC) (fun _ => one_pos) fun y A hA h => by
      have q : p' y A ⬝ᵥ v y b = c' y := by
        show _ = p' y B0 ⬝ᵥ v y b
        have := P'.agree y A hA B0 hB0 b' h bB
        rw [ve', dotProduct_smul, dotProduct_smul] at this
        have := smul_right_injective ℝ (inv_pos.2 (a0' y)).ne' this
        rw [ve, dotProduct_smul, dotProduct_smul, this]
      rw [smul_dotProduct, smul_eq_mul, q]; exact inv_mul_cancel₀ (c0' y).ne'
  have fin := slab_scale hC key aC cC cC' a0 c0 c0'
  have E1 : (fun y => a y • v y b) = r := funext fun y => (ae y).symm
  have E2 : (fun y (G : {G // G ∈ K ∧ b ∈ G}) => c y • (c y)⁻¹ • p y G.1) = fun y G => p y G.1 := funext fun y => funext fun G => by rw [smul_smul, mul_inv_cancel₀ (c0 y).ne', one_smul]
  have E3 : (fun y (G : {G // G ∈ K₁ ∧ b' ∈ G}) => c' y • (c' y)⁻¹ • p' y G.1) = fun y G => p' y G.1 := funext fun y => funext fun G => by rw [smul_smul, mul_inv_cancel₀ (c0' y).ne', one_smul]
  rw [E1, E2, E3] at fin
  have : Nonempty {G // G ∈ K ∧ b ∈ G} := ⟨⟨A0, hA0, bA⟩⟩
  have : Nonempty {G // G ∈ K₁ ∧ b' ∈ G} := ⟨⟨B0, hB0, bB⟩⟩
  exact ⟨end_body fin, end_body (fin.symm hC rr), slab_words hC rr fin⟩

end stepI

end MarkedFacets.SlabSteps
