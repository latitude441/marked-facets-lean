/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FaceExactDim.Main
public import Library.FacetAllDim.Main
public import Library.FacetsJointCompact.Approximation
public import Library.FacetsJointCompact.ExtensionReal
public import Library.Family.Host
public import Library.MarkedFaces.NumberFields
public import Library.MarkedFacetSteps.AnalysisSteps
public import Library.MarkedFacetSteps.BaseHost
public import Library.MarkedFacetSteps.BasicSquare
public import Library.MarkedFacetSteps.CapLattice
public import Library.MarkedFacetSteps.CarrierPolytope
public import Library.MarkedFacetSteps.CarrierSum
public import Library.MarkedFacetSteps.CompactDeformation
public import Library.MarkedFacetSteps.ConstantPattern
public import Library.MarkedFacetSteps.ConvexRefinement
public import Library.MarkedFacetSteps.CornerStar
public import Library.MarkedFacetSteps.CutShape
public import Library.MarkedFacetSteps.FacetChange
public import Library.MarkedFacetSteps.FacetForms
public import Library.MarkedFacetSteps.FlagFrames
public import Library.MarkedFacetSteps.FrameCaps
public import Library.MarkedFacetSteps.GluedFamily
public import Library.MarkedFacetSteps.GluedLattice
public import Library.MarkedFacetSteps.JointChoices
public import Library.MarkedFacetSteps.JointFacets
public import Library.MarkedFacetSteps.MarkedFaces
public import Library.MarkedFacetSteps.Motions
public import Library.MarkedFacetSteps.NullHomotopic
public import Library.MarkedFacetSteps.OneLattice
public import Library.MarkedFacetSteps.PointsFrames
public import Library.MarkedFacetSteps.Preparation
public import Library.MarkedFacetSteps.Prism
public import Library.MarkedFacetSteps.SaHomotopy
public import Library.MarkedFacetSteps.SecantMaps
public import Library.MarkedFacetSteps.ShapeSets
public import Library.MarkedFacetSteps.SlabCuts
public import Library.MarkedFacetSteps.SlabMatrices
public import Library.MarkedFacetSteps.SlabRules
public import Library.MarkedFacetSteps.SlackFlag
public import Library.MarkedFacetSteps.StarFrame
public import Library.MarkedFacetSteps.StarWindow
public import Library.MarkedFacetSteps.SteepCaps
public import Library.MarkedFacetSteps.StraightFamily
public import Library.MarkedFacetSteps.Triangles
public import Library.MarkedFacetSteps.Truncation
public import Library.MarkedFacetsExact.Approximation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. B = [-1, 1]^3. (a) Any two constant bodies with real algebraic vertices are related by ~. (b) B ~ AB for a diagonal A with explicit
positive entries. (c) B ~ AB if A is the unit matrix with one more entry f off the diagonal, for each explicit f.

The hull (`ends_poly`, `hull_rel`). Take the convex hull of D × {0} and D' × {1}. In homogeneous coordinates these are the points (1, 0, x) and (0, 1,
x'). Each end spans its hyperplane. A form that exposes a vertex of one end extends to the hull with a large coefficient at the other end, so all
these points are vertices, and the two ends are facets.

Its faces (`ends_face`). A face that meets both ends is given by one normal n and two offsets: it is the join of the face of D where n is least and
the face of D' where n is least, because the offsets can be adjusted such that both minima are 0. Every pair of faces that belongs to one n occurs.
For constant bodies this gives (a) at once: the hull is one polytope with real algebraic vertices.

Cubes (`cube_gap`, `cube_marks`). Let D = B and D' = AB. On B the distance of n above its minimum is a sum of three non-negative terms, one for each
coordinate, and the term is 0 for a coordinate with n_i = 0. So the face of B depends only on the signs of n, and the face of AB only on the signs of
Aᵀn. So the faces of the hull are determined by the pairs (sgn n, sgn Aᵀn) that occur. If they are the same for A(y) and A(z), the lattice is the
same.

(b) For a positive diagonal matrix the signs of n and Aᵀn agree, for each y.

(c), f of one strict sign (`signed_shear`). Write A(f) = 1 + f E_ij, i ≠ j. Let P be the positive diagonal matrix with the entry f(y)/f(z) at the
place i. Then A(f(y)) = P A(f(z)) P^(-1). So with n replaced by Pn the pairs for y are those for z, and the lattice does not depend on y.

(c), all f (`square_offset`, `combine_shears`). Put f_+ = 1 + (f + 1)²/4 and f_- = 1 + (f - 1)²/4. Both are positive and explicit, and f = f_+ - f_-.
So A(f) = A(f_+) A(-f_-). By the first case B ~ A(f_+)B and B ~ A(-f_-)B. Apply A(f_+) to the second (Step 9.a(a)): A(f_+)B ~ A(f_+)A(-f_-)B = A(f)B.
Join the two slabs (Step 9.a(c)): B ~ A(f)B.

=== STATEMENTS
* single_matrices_short : for a class F of functions on a non-empty S that is closed as the explicit functions are: (a) for any two polytopes in R^3
  with algebraic coordinates, (b) for positive diagonal matrices with entries in F, (c) for i ≠ j and each f in F. This is the statement of the paper,
  for each such class of functions. The library's forms are non-negative on the bodies, so the proof uses minima where the text uses maxima. In (c)
  the change between two values y, z of one sign is used in place of the change to the value 1 or -1. No hypothesis is added. Used from the library:
  the rules for slabs (Step 9.a).
-/

namespace MarkedFacetsShort.SlabMatrices

open Module Matrix unitInterval
open PaperM
open PT4.Dm (EV Pol)
open PT4.Jc (FunCls Expl CD CDT)
open PT4.Jl
open PT4.Ari (Basic)
open PT4.Jf (M3 NullG)

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V']
  {D : S → V → EV 3} {D' : S → V' → EV 3}

private def ends (w : V → EV 3) (u : V' → EV 3) : V ⊕ V' → EV 5 :=
  Sum.elim (fun v => pt 1 0 (w v)) (fun v => pt 0 1 (u v))

private theorem left_eval (a b : ℝ) (n x : EV 3) :
    pt a b n ⬝ᵥ pt 1 0 x = a + n ⬝ᵥ x := by
  simp only [PaperM.pt, PT4.Jl.up_dot, mul_one, mul_zero, zero_add]

private theorem right_eval (a b : ℝ) (n x : EV 3) :
    pt a b n ⬝ᵥ pt 0 1 x = b + n ⬝ᵥ x := by
  simp only [PaperM.pt, PT4.Jl.up_dot, mul_one, mul_zero, zero_add]

private theorem separate_vertex {w : V → EV 3} (hw : PU6.IsPolytope w) (v : V) :
    ∃ (a : ℝ) (n : EV 3), a + n ⬝ᵥ w v = 0 ∧
      ∀ t, t ≠ v → 0 < a + n ⬝ᵥ w t := by
  obtain ⟨l, hl, hl'⟩ := (hp_hat hw).vert v
  let q := PT4.Dm.dv l
  have ev (t : V) : q 0 + (Fin.tail q : EV 3) ⬝ᵥ w t = l (hat (w t)) := by
    have e : q ⬝ᵥ hat (w t) = l (hat (w t)) := PT4.Dm.dv_dot l _
    rw [← up_eta (n := 3) q, hat, up_dot, mul_one] at e
    exact e
  exact ⟨q 0, Fin.tail q, (ev v).trans hl, fun t ht => by rw [ev]; exact hl' t ht⟩

private theorem above_end {w : V → EV 3} (hw : PU6.IsPolytope w) (n : EV 3) :
    ∃ a : ℝ, ∀ v, 0 < a + n ⬝ᵥ w v := by
  letI : Nonempty V := poly_ne hw
  obtain ⟨t, -, ht⟩ := Finset.exists_min_image Finset.univ
    (fun v => n ⬝ᵥ w v) Finset.univ_nonempty
  refine ⟨1 - n ⬝ᵥ w t, fun v => ?_⟩
  have h : n ⬝ᵥ w t ≤ n ⬝ᵥ w v := ht v (Finset.mem_univ v)
  linarith

private theorem end_span {w : V → EV 3} (hw : PU6.IsPolytope w)
    (a : ℝ) (n : EV 3) (h : ∀ v, a + n ⬝ᵥ w v = 0) : up a n = 0 := by
  apply dot_span (hp_hat hw).span
  intro v
  rw [hat, up_dot, mul_one]
  exact h v

private theorem ends_poly {w : V → EV 3} {u : V' → EV 3}
    (hw : PU6.IsPolytope w) (hu : PU6.IsPolytope u) : PU6.HPoly (ends w u) := by
  refine ⟨span_top ?_, ⟨PT4.Dm.vd (pt 1 1 0), ?_⟩, ?_⟩
  · intro q h
    have h0 := end_span hw (q 0) (xx q) fun v => by
      have e := h (.inl v)
      change q ⬝ᵥ pt 1 0 (w v) = 0 at e
      rw [← pt_eta q, left_eval] at e
      exact e
    have h1' := end_span hu (q 1) (xx q) fun v => by
      have e := h (.inr v)
      change q ⬝ᵥ pt 0 1 (u v) = 0 at e
      rw [← pt_eta q, right_eval] at e
      exact e
    apply ext5
    · exact congrFun h0 0
    · exact congrFun h1' 0
    · exact fun i => congrFun h0 i.succ
  · intro t
    cases t <;> simp [PT4.Dm.vd_apply, ends, left_eval, right_eval]
  · intro t
    cases t with
    | inl v =>
      obtain ⟨a, n, hv, hp⟩ := separate_vertex hw v
      obtain ⟨b, hb⟩ := above_end hu n
      refine ⟨PT4.Dm.vd (pt a b n), ?_, ?_⟩
      · exact (left_eval a b n (w v)).trans hv
      · intro t ht
        rw [PT4.Dm.vd_apply]
        cases t with
        | inl k =>
          simp only [ends, Sum.elim_inl, left_eval]
          exact hp k (fun e => ht (congrArg Sum.inl e))
        | inr k =>
          simp only [ends, Sum.elim_inr, right_eval]
          exact hb k
    | inr v =>
      obtain ⟨b, n, hv, hp⟩ := separate_vertex hu v
      obtain ⟨a, ha⟩ := above_end hw n
      refine ⟨PT4.Dm.vd (pt a b n), ?_, ?_⟩
      · exact (right_eval a b n (u v)).trans hv
      · intro t ht
        rw [PT4.Dm.vd_apply]
        cases t with
        | inl k =>
          simp only [ends, Sum.elim_inl, left_eval]
          exact ha k
        | inr k =>
          simp only [ends, Sum.elim_inr, right_eval]
          exact hp k (fun e => ht (congrArg Sum.inr e))

private theorem hull_rel (hF : FunCls F) (B : Body F D) (B' : Body F D')
    (lat : ∀ y z Z, Fc (ends (D y) (D' y)) Z ↔ Fc (ends (D z) (D' z)) Z) :
    Rel F D D' := by
  refine ⟨V ⊕ V', inferInstance, fun y => ends (D y) (D' y), Sum.inl, Sum.inr,
    fun y => ends_poly (B.poly y) (B'.poly y), lat, ?_, ?_,
    Sum.inl_injective, Sum.inr_injective, ?_, ?_, ?_, ?_⟩
  · intro t
    cases t with
    | inl v => exact CV.up (cls_one hF) (CV.up (cls_zero hF) (B.expl v))
    | inr v => exact CV.up (cls_zero hF) (CV.up (cls_one hF) (B'.expl v))
  · intro y t
    cases t <;> simp [ends]
  · intro y t
    cases t <;> simp [ends, Set.mem_range]
  · intro y t
    cases t <;> simp [ends, Set.mem_range]
  · exact fun y v => ⟨1, one_pos, by simp [ends]⟩
  · exact fun y v => ⟨1, one_pos, by simp [ends]⟩

-- An offset is allowed to be strictly above the supporting value. In that
-- case the marked subset of this end is empty.
private def marks (g : V → ℝ) (P : V → Prop) : Prop :=
  ∃ a : ℝ, ∀ v, 0 ≤ a + g v ∧ (a + g v = 0 ↔ P v)

-- Moving a supporting height only requires the same set of minimizers.
-- The minimum slack is retained even when it is strictly positive.
private theorem move_offset {ι : Type} {g g' : ι → ℝ} {P : ι → Prop} (w : ι)
    (lo : ∀ v, 0 ≤ g v - g w) (lo' : ∀ v, 0 ≤ g' v - g' w)
    (ties : ∀ v, g' v - g' w = 0 ↔ g v - g w = 0)
    (h : marks g P) : marks g' P := by
  obtain ⟨a, ha⟩ := h
  have base := (ha w).1
  refine ⟨a + g w - g' w, fun v => ?_⟩
  rw [show a + g w - g' w + g' v = a + g w + (g' v - g' w) by ring]
  refine ⟨add_nonneg base (lo' v), ?_⟩
  calc
    a + g w + (g' v - g' w) = 0 ↔ a + g w = 0 ∧ g' v - g' w = 0 :=
      add_eq_zero_iff_of_nonneg base (lo' v)
    _ ↔ a + g w = 0 ∧ g v - g w = 0 := and_congr Iff.rfl (ties v)
    _ ↔ a + g w + (g v - g w) = 0 := (add_eq_zero_iff_of_nonneg base (lo v)).symm
    _ ↔ P v := by rw [show a + g w + (g v - g w) = a + g v by ring]; exact (ha v).2

private theorem ends_face (w : V → EV 3) (u : V' → EV 3) (Z : Set (V ⊕ V')) :
    Fc (ends w u) Z ↔ ∃ n : EV 3,
      marks (fun v => n ⬝ᵥ w v) (fun v => Sum.inl v ∈ Z) ∧
      marks (fun v => n ⬝ᵥ u v) (fun v => Sum.inr v ∈ Z) := by
  constructor
  · rintro ⟨q, h, h'⟩
    have e (t : V ⊕ V') : 0 ≤ q ⬝ᵥ ends w u t ∧ (q ⬝ᵥ ends w u t = 0 ↔ t ∈ Z) := by
      by_cases ht : t ∈ Z
      · exact ⟨(h t ht).ge, ⟨fun _ => ht, h t⟩⟩
      · exact ⟨(h' t ht).le, ⟨fun he => False.elim ((h' t ht).ne' he), h t⟩⟩
    refine ⟨xx q, ⟨q 0, fun v => ?_⟩, ⟨q 1, fun v => ?_⟩⟩
    · have hv := e (.inl v)
      rw [← pt_eta q] at hv
      simp only [ends, Sum.elim_inl, left_eval] at hv
      exact hv
    · have hv := e (.inr v)
      rw [← pt_eta q] at hv
      simp only [ends, Sum.elim_inr, right_eval] at hv
      exact hv
  · rintro ⟨n, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have e (t : V ⊕ V') : 0 ≤ pt a b n ⬝ᵥ ends w u t ∧
        (pt a b n ⬝ᵥ ends w u t = 0 ↔ t ∈ Z) := by
      cases t with
      | inl v =>
        simp only [ends, Sum.elim_inl, left_eval]
        exact ha v
      | inr v =>
        simp only [ends, Sum.elim_inr, right_eval]
        exact hb v
    exact ⟨pt a b n, fun t ht => (e t).2.mpr ht,
      fun t ht => lt_of_le_of_ne (e t).1 fun he => ht ((e t).2.mp he.symm)⟩

private abbrev Label := Fin 3 → Bool

-- Positive multipliers encode equality of signs, also at zero.
private def sameSigns (n m : EV 3) : Prop :=
  ∀ k, ∃ r : ℝ, 0 < r ∧ m k = n k * r

private theorem cube_gap (n : EV 3) (w v : Label)
    (h : ∀ k, 0 ≤ n k * cube v k - n k * cube w k) :
    0 ≤ n ⬝ᵥ cube v - n ⬝ᵥ cube w ∧
    (n ⬝ᵥ cube v - n ⬝ᵥ cube w = 0 ↔
      ∀ k, n k * cube v k - n k * cube w k = 0) := by
  unfold dotProduct
  rw [← Finset.sum_sub_distrib]
  have hn : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ n k * cube v k - n k * cube w k :=
    fun k _ => h k
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  simp

private theorem cube_marks {n m : EV 3} (hs : sameSigns n m) {P : Label → Prop}
    (h : marks (fun v => n ⬝ᵥ cube v) P) : marks (fun v => m ⬝ᵥ cube v) P := by
  let w : Label := fun k => if n k ≤ 0 then true else false
  have hw (v : Label) (k : Fin 3) : 0 ≤ n k * cube v k - n k * cube w k := by
    unfold cube
    by_cases hk : n k ≤ 0 <;> cases v k <;> simp [w, hk] <;> linarith
  have coord (v : Label) (k : Fin 3) :
      0 ≤ m k * cube v k - m k * cube w k ∧
      (m k * cube v k - m k * cube w k = 0 ↔ n k * cube v k - n k * cube w k = 0) := by
    obtain ⟨r, hr, he⟩ := hs k
    rw [show m k * cube v k - m k * cube w k =
      (n k * cube v k - n k * cube w k) * r by rw [he]; ring]
    exact ⟨mul_nonneg (hw v k) hr.le,
      ⟨fun e => (mul_eq_zero.mp e).resolve_right hr.ne', fun e => by rw [e, zero_mul]⟩⟩
  have hn (v : Label) := cube_gap n w v (hw v)
  have hm (v : Label) := cube_gap m w v (fun k => (coord v k).1)
  refine move_offset (g := fun v => n ⬝ᵥ cube v) (g' := fun v => m ⬝ᵥ cube v)
    w (fun v => (hn v).1) (fun v => (hm v).1) ?_ h
  intro v
  rw [(hm v).2, (hn v).2]
  exact forall_congr' fun k => (coord v k).2

private theorem transport_face {A B : M3} (Z : Set (Label ⊕ Label))
    (h : ∀ n : EV 3, ∃ m : EV 3, sameSigns n m ∧ sameSigns (n ᵥ* A) (m ᵥ* B))
    (hz : Fc (ends cube (fun v => A *ᵥ cube v)) Z) :
    Fc (ends cube (fun v => B *ᵥ cube v)) Z := by
  rw [ends_face] at hz ⊢
  obtain ⟨n, h₀, h₁⟩ := hz
  obtain ⟨m, hm, hm'⟩ := h n
  refine ⟨m, cube_marks hm h₀, ?_⟩
  simp only [dotProduct_mulVec] at h₁ ⊢
  exact cube_marks hm' h₁

private theorem cube_image_body (hF : FunCls F) (A : S → M3)
    (ar : ∀ i j, (fun y => A y i j) ∈ F) (ad : ∀ y, (A y).det ≠ 0) :
    Body F (fun y v => A y *ᵥ cube v) := by
  have e (y : S) (v : Label) :
      hat (A y *ᵥ cube v) = (1 : ℝ) • affE (ad y) (hat (cube v)) := by
    rw [one_smul]
    rfl
  refine ⟨fun y => poly_of_hat (hp_equiv (affE (ad y)) (fun _ => one_pos)
    (e y) (hp_hat cube_poly)), ?_, fun v =>
      cv_mulVec hF ar ((body_const hF cube_poly cube_alg).expl v)⟩
  intro y z Z
  rw [show (Equiv.refl Label) '' Z = Z by simp, ← fc_hat, ← fc_hat,
    fc_equiv (affE (ad y)) (fun _ => one_pos) (e y),
    fc_equiv (affE (ad z)) (fun _ => one_pos) (e z)]

private theorem cube_hull (hF : FunCls F) (A : S → M3)
    (ar : ∀ i j, (fun y => A y i j) ∈ F) (ad : ∀ y, (A y).det ≠ 0)
    (hs : ∀ y z : S, ∀ n : EV 3, ∃ m : EV 3,
      sameSigns n m ∧ sameSigns (n ᵥ* A y) (m ᵥ* A z)) :
    Rel F (fun _ : S => cube) (fun y v => A y *ᵥ cube v) := by
  apply hull_rel hF (body_const hF cube_poly cube_alg) (cube_image_body hF A ar ad)
  exact fun y z Z => ⟨transport_face Z (hs y z), transport_face Z (hs z y)⟩

private theorem positive_diagonal (hF : FunCls F) (a : S → EV 3)
    (ha : CV F a) (hp : ∀ y i, 0 < a y i) :
    Rel F (fun _ : S => cube) (fun y v => diagonal (a y) *ᵥ cube v) := by
  refine cube_hull hF (fun y => diagonal (a y)) ?_ ?_ ?_
  · intro i j
    by_cases h : i = j
    · subst j
      simpa only [diagonal_apply_eq] using ha i
    · simpa only [diagonal_apply_ne _ h] using cls_zero hF
  · intro y
    rw [det_diagonal]
    exact (Finset.prod_pos fun i _ => hp y i).ne'
  · intro y z n
    refine ⟨n, fun k => ⟨1, one_pos, (mul_one _).symm⟩, fun k => ?_⟩
    refine ⟨a z k / a y k, div_pos (hp z k) (hp y k), ?_⟩
    simp only [vecMul_diagonal]
    calc
      n k * a z k = n k * (a z k / a y k * a y k) := by
        rw [div_mul_cancel₀ _ (hp y k).ne']
      _ = n k * a y k * (a z k / a y k) := by ring

private theorem shear_dual (i j : Fin 3) (t : ℝ) (n : EV 3) (k : Fin 3) :
    (n ᵥ* transvection i j t) k = n k + if k = j then n i * t else 0 := by
  change (∑ l, n l * transvection i j t l k) = _
  simp only [transvection, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  by_cases h : k = j
  · subst k
    simp [Matrix.one_apply, Matrix.single_apply, mul_ite]
  · simp [Matrix.one_apply, Matrix.single_apply, mul_ite, h, Ne.symm h]

private theorem shear_apply (i j : Fin 3) (t : ℝ) (x : EV 3) (k : Fin 3) :
    (transvection i j t *ᵥ x) k = x k + if k = i then t * x j else 0 := by
  change (∑ l, transvection i j t k l * x l) = _
  simp only [transvection, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  by_cases h : k = i
  · subst k
    simp [Matrix.one_apply, Matrix.single_apply, ite_mul]
  · simp [Matrix.one_apply, Matrix.single_apply, ite_mul, h, Ne.symm h]

private theorem shear_entries (hF : FunCls F) (i j : Fin 3) (ij : i ≠ j)
    {f : S → ℝ} (hf : f ∈ F) :
    ∀ k l, (fun y => transvection i j (f y) k l) ∈ F := by
  intro k l
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    simpa [transvection, Matrix.one_apply, ij, Ne.symm ij] using hf
  · have e : (fun y => transvection i j (f y) k l) =
        fun _ : S => (1 : M3) k l := by
      funext y
      simp [transvection, Matrix.single_apply_of_ne _ _ _ _ _ h]
    rw [e]
    by_cases hkl : k = l
    · subst l
      simpa only [one_apply_eq] using cls_one hF
    · simpa only [one_apply_ne hkl] using cls_zero hF

private theorem shear_det (i j : Fin 3) (ij : i ≠ j) (f : S → ℝ) (y : S) :
    (transvection i j (f y)).det ≠ 0 := by
  rw [det_transvection_of_ne i j ij]
  exact one_ne_zero

-- With r = (s f(y))/(s f(z)), multiplying the i-th normal coordinate
-- by r implements the composite change of diagonal conjugating matrices.
private theorem signed_shear (hF : FunCls F) (i j : Fin 3) (ij : i ≠ j)
    {f : S → ℝ} (hf : f ∈ F)
    (ratio : ∀ y z, ∃ r : ℝ, 0 < r ∧ r * f z = f y) :
    Rel F (fun _ : S => cube) (fun y v => transvection i j (f y) *ᵥ cube v) := by
  refine cube_hull hF (fun y => transvection i j (f y))
    (shear_entries hF i j ij hf) (shear_det i j ij f) ?_
  intro y z n
  obtain ⟨r, hr, he⟩ := ratio y z
  let m : EV 3 := fun k => if k = i then n k * r else n k
  have hnm : sameSigns n m := by
    intro k
    by_cases h : k = i
    · exact ⟨r, hr, if_pos h⟩
    · exact ⟨1, one_pos, by simp [m, h]⟩
  refine ⟨m, hnm, fun k => ?_⟩
  rw [shear_dual, shear_dual]
  by_cases hk : k = j
  · subst k
    refine ⟨1, one_pos, ?_⟩
    simp [m, Ne.symm ij, mul_assoc, he]
  · simp only [if_neg hk, add_zero]
    exact hnm k

private theorem square_offset (hF : FunCls F) {g : S → ℝ} (hg : g ∈ F) :
    (fun y => 1 + (g y)^2 / 4) ∈ F := by
  have four : (fun _ : S => (4 : ℝ)) ∈ F := by simpa using cls_nat hF 4
  have invFour := hF.inv _ four (fun _ => by norm_num)
  simpa only [pow_two, div_eq_mul_inv] using
    hF.add _ (cls_one hF) _ (hF.mul _ (hF.mul _ hg _ hg) _ invFour)

private theorem combine_shears (i j : Fin 3) (ij : i ≠ j) (a b : ℝ) (x : EV 3) :
    transvection i j a *ᵥ (transvection i j b *ᵥ x) =
      transvection i j (a + b) *ᵥ x := by
  funext k
  by_cases hk : k = i <;> simp [shear_apply, hk, Ne.symm ij] <;> ring

private theorem general_shear (hF : FunCls F) [Nonempty S]
    (i j : Fin 3) (ij : i ≠ j) (f : S → ℝ) (hf : f ∈ F) :
    Rel F (fun _ : S => cube) (fun y v => transvection i j (f y) *ᵥ cube v) := by
  let p : S → ℝ := fun y => 1 + (f y + 1)^2 / 4
  let q : S → ℝ := fun y => 1 + (f y - 1)^2 / 4
  have pr : p ∈ F := square_offset hF (hF.add _ hf _ (cls_one hF))
  have qr : q ∈ F := square_offset hF (cls_sub hF hf (cls_one hF))
  have pp (y : S) : 0 < p y := by unfold p; positivity
  have qp (y : S) : 0 < q y := by unfold q; positivity
  have rp := signed_shear hF i j ij pr (fun y z =>
    ⟨p y / p z, div_pos (pp y) (pp z), div_mul_cancel₀ _ (pp z).ne'⟩)
  have rn := signed_shear hF i j ij (cls_neg hF qr) (fun y z =>
    ⟨q y / q z, div_pos (qp y) (qp z), by rw [mul_neg, div_mul_cancel₀ _ (qp z).ne']⟩)
  have B := body_const hF cube_poly cube_alg
  have Bp := cube_image_body hF (fun y => transvection i j (p y))
    (shear_entries hF i j ij pr) (shear_det i j ij p)
  have Bn := cube_image_body hF (fun y => transvection i j (-q y))
    (shear_entries hF i j ij (cls_neg hF qr)) (shear_det i j ij (fun y => -q y))
  have Bf := cube_image_body hF (fun y => transvection i j (f y))
    (shear_entries hF i j ij hf) (shear_det i j ij f)
  have mapped := (rules_for_slabs hF B B Bn).1 rn (fun y => transvection i j (p y))
    (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (shear_entries hF i j ij pr) (shear_det i j ij p)
    (cls_one hF) (fun _ => one_pos) (CV.zero hF) (CV.zero hF)
  have split_f (y : S) : p y + -q y = f y := by unfold p q; ring
  simp only [add_zero, one_smul, combine_shears i j ij, split_f] at mapped
  exact (rules_for_slabs hF B Bp Bf).2.2.1 rp mapped

/-- Step 9.d, using the common normal description of faces of the hull. -/
theorem single_matrices_short (hF : FunCls F) [Nonempty S] :
    (∀ (V V' : Type) [Fintype V] [Fintype V'] (w : V → EV 3) (w' : V' → EV 3), PU6.IsPolytope w → PU6.IsPolytope w' → (∀ v i, IsAlgebraic ℚ (w v i)) → (∀ v i, IsAlgebraic ℚ (w' v i)) → Rel F (fun _ : S => w) fun _ => w') ∧
    (∀ a : S → EV 3, CV F a → (∀ y i, 0 < a y i) → Rel F (fun _ : S => cube) fun y v => diagonal (a y) *ᵥ cube v) ∧
    ∀ (i j : Fin 3), i ≠ j → ∀ f ∈ F, Rel F (fun _ : S => cube) fun y v => transvection i j (f y) *ᵥ cube v := by
  refine ⟨?_, positive_diagonal hF, general_shear hF⟩
  intro U U' _ _ w w' hw hw' ha ha'
  exact hull_rel hF (body_const hF hw ha) (body_const hF hw' ha') (fun _ _ _ => Iff.rfl)

end MarkedFacetsShort.SlabMatrices
