/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FrameCondition

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Lists of faces of real polytopes, forms in the class, the quotient of two factors.
`ratio_cls`: take the basis (g(v_k)/l1(g(v_k)), k = 0..D; g'(w_0)/l0) and the vector g'(w_1)/l0. T carries the same basis of h to beta, .., beta, alpha times this one and the vector to alpha times this one. So the coordinates n_k (for g) and m_k (for h) satisfy alpha n_k = beta m_k for k <= D, and not all of these m_k are 0, because h'(w_1) is not a multiple of h'(w_0). So beta/alpha = sum n_k m_k / sum m_k^2.

Notes on the statements. No compactness and no connectedness; the class is any `FunCls`.

=== STATEMENTS
* `facA_of`: a marked face of a polytope, carried by a linear bijection, is a list `FacA`.
* `crn_exD`: a list has a corner;
* `crn_li`: its vectors are linearly independent.
* `form_mult`: a form that is 0 on the corner of a facet list is a multiple of any other one.
* `forms_clsD`: facet lists that have forms in position at each point have such forms in the class.
* `ratio_cls`: if T carries two facet lists h, h' to multiples of g, g' and the forms m0, m1 to alpha l0, beta l1, then beta/alpha is in the class, also if alpha, beta and T are not.
* `mXD_lin`: T carries the frames of h to beta times the frames of g.
* `form_clsD`: a face has a form in the class
* `snoc_li'`: independent vectors of m = 0 and one vector outside
-/

/-! # Marked faces every dim: face lists

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dw

open PT4.Dm PT4.Dma.C1 PT4.Noc

open PT4.GConv (Vf rk face_rk_lt vf_univ vf_empty isFace_vf rk_univ rk_fac fac_sep)

open PT4.Mx (CrnX)

open PT4.Jc (FunCls)

open PT4.Jl (CV cls_sub cls_dot cls_sum mem_congr cls_one cls_zero nFm nFm_val ext_ft)

open PT4.Jk (face_face vf_tr tr_symm rank_tr)

open PT4Fin (Eh hom)

open PT4.Coo (Jd jd_ve hpoly_ve vf_ve vf_dot' vf_of_dot)

section poly

variable {D : ℕ} {U : Type} [Fintype U]

omit [Fintype U] in
theorem rk_veD (w : U → Fin (D + 1) → ℝ) (Z : Set U) : rk (fun u => ve (w u)) Z = rk (hom w) Z := by
  have e : (fun u => ve (w u)) '' Z = Jd '' (hom w '' Z) := by
    rw [Set.image_image]; exact Set.image_congr fun u _ => (jd_ve w u).symm
  unfold rk
  rw [e, show (Jd : Eh (D + 1) → EV (D + 2)) = ⇑(Jd.toLinearMap) from rfl, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq Jd _

theorem ext_veD {w : U → Fin (D + 1) → ℝ} (hw : PU6.IsPolytope w) {Z : Set U} (hZ : PT4Fin.IsFacet w Z) : PT4.Dm.Ext (fun u => ve (w u)) Z := by
  refine (ext_ft (L := {Z | PU6.IsFace w Z}) (fun Z => ?_) Z).2 ⟨hZ.1, ?_, fun Z' h1 h2 h3 => ?_⟩
  · refine Iff.trans ⟨fun ⟨n, a, b⟩ => vf_of_dot a b, fun h => vf_dot' h⟩ (vf_ve w Z)
  · rintro rfl
    have a : rk (hom w) Set.univ = D + 1 := rk_fac hw ⟨Set.univ, hZ⟩
    have b := rk_univ hw
    omega
  · by_contra q
    have a : rk (hom w) Z = D + 1 := rk_fac hw ⟨Z, hZ⟩
    have b := rk_univ hw
    have c := face_rk_lt ((isFace_vf w _).1 hZ.1) (lt_of_le_of_ne h3 (Ne.symm q))
    have d := face_rk_lt ((isFace_vf w _).1 h1) (lt_of_le_of_ne (Set.subset_univ _) h2)
    omega

/-- a face has a form in the class -/
theorem form_clsD {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {Q : S → U → Fin (D + 1) → ℝ} (cx : ∀ u, CV F fun y => ve (Q y u)) (hP : ∀ y, PU6.IsPolytope (Q y)) (hC : ∀ y y' Z, PU6.IsFace (Q y) Z ↔ PU6.IsFace (Q y') Z) {Z0 : Set U} (hZ : ∀ y, PU6.IsFace (Q y) Z0) :
    ∃ l : S → EV (D + 2), CV F l ∧ ∀ y, Fm (fun u => ve (Q y u)) Z0 (l y) := by
  classical
  rcases isEmpty_or_nonempty S with hS | ⟨⟨y0⟩⟩
  · exact ⟨fun _ => 0, fun _ => cls_zero hF, fun y => hS.elim y⟩
  have sep : ∀ u, u ∉ Z0 → ∃ Z : Set U, PT4Fin.IsFacet (Q y0) Z ∧ Z0 ⊆ Z ∧ u ∉ Z := fun u hu => by
    obtain ⟨Z, h1, h2⟩ := fac_sep (Q y0) Z0 ((isFace_vf _ _).1 (hZ y0)) u hu
    exact ⟨Z.1, Z.2, h1, h2⟩
  choose! Z z1 z2 z3 using sep
  have zy : ∀ y u, u ∉ Z0 → PT4Fin.IsFacet (Q y) (Z u) := fun y u hu => by
    have := z1 u hu
    unfold PT4Fin.IsFacet at this ⊢
    have fe : ∀ Z, PT4Fin.IsFace (Q y) Z ↔ PT4Fin.IsFace (Q y0) Z := hC y y0
    simpa only [fe] using this
  let t : U → S → EV (D + 2) := fun u y => if u ∈ Z0 then 0 else nFm (fun v => ve (Q y v)) (Z u) u
  have tv : ∀ u y v, u ∉ Z0 → 0 ≤ t u y ⬝ᵥ ve (Q y v) ∧ (t u y ⬝ᵥ ve (Q y v) = 0 ↔ v ∈ Z u) := fun u y v hu => by
    have := nFm_val (hpoly_ve (hP y)) (ext_veD (hP y) (zy y u hu)) (z3 u hu) v
    simpa only [t, hu, ite_false] using this
  have t0 : ∀ u y v, u ∈ Z0 → t u y ⬝ᵥ ve (Q y v) = 0 := fun u y v hu => by simp only [t, hu, ite_true, zero_dotProduct]
  have tn : ∀ u y v, 0 ≤ t u y ⬝ᵥ ve (Q y v) := fun u y v => by
    by_cases h : u ∈ Z0
    exacts [(t0 u y v h).ge, (tv u y v h).1]
  have pp : ∀ y u, u ∉ Z0 → 0 < (∑ u', t u' y) ⬝ᵥ ve (Q y u) := fun y u hu => by
    rw [sum_dotProduct]
    exact Finset.sum_pos' (fun u' _ => tn u' y u) ⟨u, Finset.mem_univ _, lt_of_le_of_ne (tn u y u) fun q => z3 u hu ((tv u y u hu).2.1 q.symm)⟩
  refine ⟨fun y => ∑ u, t u y, CV.sum hF fun u => ?_, fun y => ⟨fun u => ?_, fun u => ⟨fun h => ?_, fun hu => ?_⟩⟩⟩
  · by_cases h : u ∈ Z0
    · simp only [t, h, ite_true]; exact fun i => cls_zero hF
    · simp only [t, h, ite_false]; exact CV.nFm hF cx (Z u) u
  · rw [sum_dotProduct]; exact Finset.sum_nonneg fun u' _ => tn u' y u
  · by_contra q; exact (pp y u q).ne' h
  · rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun u' _ => ?_
    by_cases h : u' ∈ Z0
    exacts [t0 _ _ _ h, (tv u' y u h).2.2 (z2 u' h hu)]

/-- a marked face of a polytope, carried by a linear bijection, is a list -/
theorem facA_of {w : U → Fin (D + 1) → ℝ} (hw : PU6.IsPolytope w) {V : Type} {e : V → U} (inj : Function.Injective e) (hF : PU6.IsFace w (Set.range e)) {a : ℕ} (hr : finrank ℝ (Submodule.span ℝ (Set.range fun v => hom w (e v))) = a + 1) {L : Set (Set V)} (hL : ∀ Z, PU6.IsFace w (e '' Z) ↔ Z ∈ L)
    {g : V → EV (D + 2)} (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) {k : V → ℝ} (hT : ∀ v, 0 < k v ∧ T (hom w (e v)) = k v • g v) : FacA a L g := by
  have : Finite V := Finite.of_injective e inj
  have : Fintype V := Fintype.ofFinite V
  have t : ∀ Z, PT4.Dma.C1.Fc g Z ↔ PU6.IsFace w (e '' Z) := fun Z => by
    constructor
    · rintro ⟨n, a, b⟩
      exact (isFace_vf _ _).2 (face_face ((isFace_vf _ _).1 hF) (vf_tr T.toLinearMap hT (vf_of_dot a b)))
    · intro h
      obtain ⟨f, f0, f1⟩ := (isFace_vf _ _).1 h
      refine vf_dot' (vf_tr T.symm.toLinearMap (tr_symm T hT) (Z := Z) ⟨f, fun v hv => f0 _ ⟨v, hv, rfl⟩, fun v hv => f1 _ ?_⟩)
      rintro ⟨v', h', q⟩; exact hv (inj q ▸ h')
  refine ⟨(rank_tr T hT).trans hr, (t ∅).2 ?_, fun v => (t {v}).2 ?_, fun Z => (t Z).trans (hL Z)⟩
  · rw [Set.image_empty]; exact (isFace_vf w _).2 (vf_empty _)
  · rw [Set.image_singleton]; exact PT4Fin.face_vertex w hw.2 _

end poly

section lst

variable {D : ℕ}

/-- a list has a corner -/
theorem crn_exD {a : ℕ} {V : Type} [Fintype V] {L : Set (Set V)} {g : V → EV (D + 2)} (K : FacA a L g) : ∃ v : Fin (a + 1) → V, CrnX L v := by
  have fc : ∀ Z, Vf g Z → Z ∈ L := fun Z h => (K.ls Z).1 (vf_dot' h)
  have h0 : Vf g ∅ := by obtain ⟨n, p, q⟩ := K.pt; exact vf_of_dot p q
  have hr : rk g Set.univ = a + 1 := by unfold rk; rw [Set.image_univ]; exact K.rk
  obtain ⟨c, -, c2⟩ := PT4.Au.chain h0 (a + 1) Set.univ (vf_univ g) hr
  have ss : ∀ i < a + 1, c i ⊂ c (i + 1) := fun i hi => (c2 i hi).2.1
  have mono : ∀ k ≤ a + 1, ∀ i ≤ k, c i ⊆ c k := by
    intro k
    induction k with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ k ih =>
      intro hk i hi
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact (ih (by omega) i (by omega)).trans (ss k (by omega)).1
      · rw [show i = k + 1 by omega]
  choose p p1 p2 using fun (i : ℕ) (hi : i < a + 1) => Set.exists_of_ssubset (ss i hi)
  exact ⟨fun i => p i i.2, fun i => c i, fun i => fc _ (c2 i i.2).1, fun i => p2 i i.2, fun i k h => ⟨mono k k.2.le i (le_of_lt h), mono k k.2.le _ h (p1 i i.2)⟩⟩

/-- the vectors of a corner are linearly independent -/
theorem crn_li {a : ℕ} {V : Type} {L : Set (Set V)} {g : V → EV (D + 2)} (K : FacA a L g) {v : Fin (a + 1) → V} (C : CrnX L v) : LinearIndependent ℝ fun k => g (v k) := by
  obtain ⟨φ, c1, c2, c3⟩ := C
  choose n n0 n1 using fun i => (K.ls (φ i)).2 (c1 i)
  exact tri_li _ n (fun i => i.1) Fin.val_injective (fun i k h => n0 k _ (c3 i k h).2) fun k => (n1 k _ (c2 k)).ne'

theorem exp_li {n : ℕ} {b : Fin n → EV n} (hb : LinearIndependent ℝ b) (z : EV n) : z = ∑ k, (z ᵥ* (Matrix.of b)⁻¹) k • b k := by
  have h : IsUnit (Matrix.of b).det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hb)
  have e : z = (z ᵥ* (Matrix.of b)⁻¹) ᵥ* Matrix.of b := by rw [vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]
  refine e.trans ?_
  rw [vecMul_eq_sum]; rfl

theorem inv_cls {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {n : ℕ} {b : S → Fin n → EV n} (cb : ∀ k, CV F fun y => b y k) (hb : ∀ y, LinearIndependent ℝ (b y)) (i j : Fin n) : (fun y => (Matrix.of (b y))⁻¹ i j) ∈ F :=
  PT4.Cnc.c_inv hF (A := fun y => Matrix.of (b y)) (fun i j => cb i j) (fun y => isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 (hb y)))) i j

/-- independent vectors of m = 0 and one vector outside -/
theorem snoc_li' {r : Fin (D + 1) → EV (D + 2)} {m ρ : EV (D + 2)} (h : LinearIndependent ℝ r) (h0 : ∀ k, m ⬝ᵥ r k = 0) (h1 : m ⬝ᵥ ρ ≠ 0) : LinearIndependent ℝ (Fin.snoc r ρ : Fin (D + 2) → EV (D + 2)) :=
  snoc_li (s := (m ⬝ᵥ ρ)⁻¹ • m) h (fun k => by rw [smul_dotProduct, h0, smul_zero]) (by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h1])

/-- two forms that are 0 on the same D + 1 independent vectors -/
theorem form_mult {r : Fin (D + 1) → EV (D + 2)} (hr : LinearIndependent ℝ r) {n m ρ : EV (D + 2)} (n0 : ∀ k, n ⬝ᵥ r k = 0) (m0 : ∀ k, m ⬝ᵥ r k = 0) (mρ : m ⬝ᵥ ρ ≠ 0) : ∃ β : ℝ, ∀ z, n ⬝ᵥ z = β * (m ⬝ᵥ z) := by
  refine ⟨(n ⬝ᵥ ρ) * (m ⬝ᵥ ρ)⁻¹, fun z => ?_⟩
  have e := exp_li (snoc_li' hr m0 mρ) z
  rw [Fin.sum_univ_castSucc] at e
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at e
  generalize (z ᵥ* (Matrix.of (Fin.snoc r ρ : Fin (D + 2) → EV (D + 2)))⁻¹) = c at e
  have h1 : ∀ l : EV (D + 2), (∀ k, l ⬝ᵥ r k = 0) → l ⬝ᵥ z = c (Fin.last _) * (l ⬝ᵥ ρ) := fun l hl => by
    rw [e, dotProduct_add, dotProduct_sum, Finset.sum_eq_zero fun k _ => by rw [dotProduct_smul, hl, smul_zero], zero_add, dotProduct_smul, smul_eq_mul]
  rw [h1 n n0, h1 m m0]; field_simp

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- **FORMS IN POSITION IN THE CLASS** -/
theorem forms_clsD {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV (D + 2)} (cg : ∀ j v, CV F fun y => g y j v) (K : ∀ y j, FacA D (L j) (g y j)) {v : ∀ j, Fin (D + 1) → V j} (C : ∀ j, CrnX (L j) (v j)) (P : ∀ y, ∃ l, PosMD (g y) l) :
    ∃ l : J → S → EV (D + 2), (∀ j, CV F (l j)) ∧ ∀ y, PosMD (g y) fun j => l j y := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  choose o ho using fun j : J => exists_ne j
  choose lt hlt using P
  let b : J → S → Fin (D + 2) → EV (D + 2) := fun j y => Fin.snoc (fun k => g y j (v j k)) (g y (o j) (v (o j) 0))
  have bl : ∀ j y, LinearIndependent ℝ (b j y) := fun j y => snoc_li' (m := lt y j) (crn_li (K y j) (C j)) (fun k => (hlt y).z j _) ((hlt y).p j (o j) (ho j).symm _).ne'
  have cb : ∀ j k, CV F fun y => b j y k := fun j k => by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · intro i; exact mem_congr (cg (o j) (v (o j) 0) i) fun y => by simp only [b, Fin.snoc_last]
    · intro i; exact mem_congr (cg j (v j k) i) fun y => by simp only [b, Fin.snoc_castSucc]
  let l : J → S → EV (D + 2) := fun j y a => (Matrix.of (b j y))⁻¹ a (Fin.last _)
  have lb : ∀ j y k, l j y ⬝ᵥ b j y k = if k = Fin.last _ then 1 else 0 := fun j y k => by
    have h : IsUnit (Matrix.of (b j y)).det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 (bl j y))
    have := congrFun (congrFun (mul_nonsing_inv _ h) k) (Fin.last _)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [dotProduct_comm]; exact this
  refine ⟨l, fun j i => inv_cls hF (cb j) (bl j) i _, fun y => ?_⟩
  have key : ∀ j, ∃ β : ℝ, 0 < β ∧ ∀ z, l j y ⬝ᵥ z = β * (lt y j ⬝ᵥ z) := fun j => by
    have hp := (hlt y).p j (o j) (ho j).symm (v (o j) 0)
    obtain ⟨β, hβ⟩ := form_mult (crn_li (K y j) (C j)) (n := l j y) (m := lt y j) (ρ := g y (o j) (v (o j) 0)) (fun k => by
      have := lb j y k.castSucc
      rw [if_neg (Fin.castSucc_lt_last k).ne] at this; simpa only [b, Fin.snoc_castSucc] using this) (fun k => (hlt y).z j _) hp.ne'
    refine ⟨β, ?_, hβ⟩
    have := lb j y (Fin.last _)
    rw [if_pos rfl] at this
    simp only [b, Fin.snoc_last] at this
    rw [hβ] at this
    exact (pos_iff_pos_of_mul_pos (this ▸ one_pos)).2 hp
  refine ⟨fun j a => ?_, fun i j ij a => ?_⟩
  · obtain ⟨β, -, h⟩ := key j; rw [h, (hlt y).z, mul_zero]
  · obtain ⟨β, h0, h⟩ := key i; rw [h]; exact mul_pos h0 ((hlt y).p i j ij a)

theorem nr_linD {V : Type} {g h : V → EV (D + 2)} {T : EV (D + 2) →ₗ[ℝ] EV (D + 2)} {l m : EV (D + 2)} {β : ℝ} (b0 : β ≠ 0) (hT : ∀ z, l ⬝ᵥ T z = β * (m ⬝ᵥ z)) {v : V} {k : ℝ} (k0 : 0 < k) (e : T (h v) = k • g v) (h0 : m ⬝ᵥ h v ≠ 0) : T (nr m h v) = β • nr l g v := by
  have q := hT (h v)
  rw [e, dotProduct_smul, smul_eq_mul] at q
  have q1 : l ⬝ᵥ g v ≠ 0 := fun z => by rw [z, mul_zero] at q; exact mul_ne_zero b0 h0 q.symm
  unfold nr
  rw [map_smul, e, smul_smul, smul_smul]
  congr 1
  have := k0.ne'
  field_simp
  linarith

/-- **THE QUOTIENT OF THE FACTORS IS IN THE CLASS** -/
theorem ratio_cls {S : Type} {F : Set (S → ℝ)} (hF : FunCls F) {V V' : Type} {L : Set (Set V)} {g h : S → V → EV (D + 2)} {g' h' : S → V' → EV (D + 2)} (cg : ∀ v, CV F fun y => g y v) (cg' : ∀ v, CV F fun y => g' y v) (ch : ∀ v, CV F fun y => h y v) (ch' : ∀ v, CV F fun y => h' y v)
    (K : ∀ y, FacA D L (g y)) (Kh : ∀ y, FacA D L (h y)) {v : Fin (D + 1) → V} (C : CrnX L v) {w0 w1 : V'} (ne : ∀ y (r : ℝ), h' y w1 ≠ r • h' y w0)
    {l0 l1 m0 m1 : S → EV (D + 2)} (c1 : CV F l0) (c2 : CV F l1) (c3 : CV F m0) (c4 : CV F m1) (a1 : ∀ y v, l0 y ⬝ᵥ g y v = 0) (a2 : ∀ y v, 0 < l1 y ⬝ᵥ g y v) (a3 : ∀ y v, 0 < l0 y ⬝ᵥ g' y v) (b1 : ∀ y v, m0 y ⬝ᵥ h y v = 0) (b2 : ∀ y v, 0 < m1 y ⬝ᵥ h y v) (b3 : ∀ y v, 0 < m0 y ⬝ᵥ h' y v)
    {T : S → EV (D + 2) →ₗ[ℝ] EV (D + 2)} {k : S → V → ℝ} {k' : S → V' → ℝ} (k0 : ∀ y v, 0 < k y v) (k1 : ∀ y v, 0 < k' y v) (e : ∀ y v, T y (h y v) = k y v • g y v) (e' : ∀ y v, T y (h' y v) = k' y v • g' y v)
    {α β : S → ℝ} (α0 : ∀ y, 0 < α y) (β0 : ∀ y, 0 < β y) (ha : ∀ y z, l0 y ⬝ᵥ T y z = α y * (m0 y ⬝ᵥ z)) (hb : ∀ y z, l1 y ⬝ᵥ T y z = β y * (m1 y ⬝ᵥ z)) : ∃ c ∈ F, ∀ y, β y = c y * α y := by
  have bas : ∀ {g : S → V → EV (D + 2)} {g' : S → V' → EV (D + 2)} {l0 l1 : S → EV (D + 2)}, (∀ v, CV F fun y => g y v) → (∀ v, CV F fun y => g' y v) → (∀ y, FacA D L (g y)) → CV F l0 → CV F l1 → (∀ y v, l0 y ⬝ᵥ g y v = 0) → (∀ y v, 0 < l1 y ⬝ᵥ g y v) → (∀ y v, 0 < l0 y ⬝ᵥ g' y v) →
      ∃ n : S → Fin (D + 2) → ℝ, (∀ i, (fun y => n y i) ∈ F) ∧ (∀ y, LinearIndependent ℝ (Fin.snoc (fun i => nr (l1 y) (g y) (v i)) (nr (l0 y) (g' y) w0) : Fin (D + 2) → EV (D + 2))) ∧ ∀ y, nr (l0 y) (g' y) w1 = ∑ i, n y i • (Fin.snoc (fun i => nr (l1 y) (g y) (v i)) (nr (l0 y) (g' y) w0) : Fin (D + 2) → EV (D + 2)) i := by
    intro g g' l0 l1 cg cg' K c1 c2 a1 a2 a3
    have nd : ∀ {V : Type} (l n : EV (D + 2)) (g : V → EV (D + 2)) (v : V), n ⬝ᵥ nr l g v = (l ⬝ᵥ g v)⁻¹ * (n ⬝ᵥ g v) := fun l n g v => by unfold nr; rw [dotProduct_smul, smul_eq_mul]
    have li : ∀ y, LinearIndependent ℝ (Fin.snoc (fun i => nr (l1 y) (g y) (v i)) (nr (l0 y) (g' y) w0) : Fin (D + 2) → EV (D + 2)) := fun y => by
      refine snoc_li' (m := l0 y) ?_ (fun i => by rw [nd, a1, mul_zero]) (by rw [nd]; exact (mul_pos (inv_pos.2 (a3 y _)) (a3 y _)).ne')
      exact (crn_li (K y) C).units_smul fun i => Units.mk0 _ (inv_pos.2 (a2 y (v i))).ne'
    have cb : ∀ i, CV F fun y => (Fin.snoc (fun i => nr (l1 y) (g y) (v i)) (nr (l0 y) (g' y) w0) : Fin (D + 2) → EV (D + 2)) i := fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro a; exact mem_congr (cv_smul hF (hF.inv _ (CV.dot hF c1 (cg' w0)) fun y => (a3 y w0).ne') (cg' w0) a) fun y => by beta_reduce; rw [Fin.snoc_last]; rfl
      · intro a; exact mem_congr (cv_smul hF (hF.inv _ (CV.dot hF c2 (cg (v i))) fun y => (a2 y _).ne') (cg (v i)) a) fun y => by beta_reduce; rw [Fin.snoc_castSucc]; rfl
    refine ⟨fun y => nr (l0 y) (g' y) w1 ᵥ* (Matrix.of (Fin.snoc (fun i => nr (l1 y) (g y) (v i)) (nr (l0 y) (g' y) w0) : Fin (D + 2) → EV (D + 2)))⁻¹, fun i => ?_, li, fun y => exp_li (li y) _⟩
    exact cls_dot hF (cv_smul hF (hF.inv _ (CV.dot hF c1 (cg' w1)) fun y => (a3 y w1).ne') (cg' w1)) fun a => inv_cls hF cb li a i
  obtain ⟨n, n1, n2, n3⟩ := bas cg cg' K c1 c2 a1 a2 a3
  obtain ⟨p, p1, -, p3⟩ := bas ch ch' Kh c3 c4 b1 b2 b3
  -- the relation of the coordinates
  have rel : ∀ y (i : Fin (D + 1)), α y * n y i.castSucc = β y * p y i.castSucc := fun y i => by
    have h1 := congrArg (T y) (p3 y)
    rw [nr_linD (α0 y).ne' (ha y) (k1 y w1) (e' y w1) (b3 y w1).ne', map_sum, Fin.sum_univ_castSucc] at h1
    simp only [map_smul, Fin.snoc_castSucc, Fin.snoc_last, nr_linD (α0 y).ne' (ha y) (k1 y w0) (e' y w0) (b3 y w0).ne', nr_linD (β0 y).ne' (hb y) (k0 y _) (e y _) (b2 y _).ne'] at h1
    have h2 := congrArg (α y • ·) (n3 y)
    beta_reduce at h2
    rw [Fin.sum_univ_castSucc] at h2
    simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_add, Finset.smul_sum] at h2
    have h3 := h2.symm.trans h1
    have h4 := Fintype.linearIndependent_iff.1 (n2 y) (Fin.snoc (fun i => α y * n y i.castSucc - β y * p y i.castSucc) (α y * n y (Fin.last _) - α y * p y (Fin.last _))) (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_smul, Finset.sum_sub_distrib, mul_smul]
      have h5 := sub_eq_zero.2 h3
      simp only [smul_comm (p y _) (β y), smul_comm (p y _) (α y)] at h5
      rw [← h5]; abel) i.castSucc
    rw [Fin.snoc_castSucc] at h4; exact sub_eq_zero.1 h4
  have pp : ∀ y, 0 < ∑ i : Fin (D + 1), p y i.castSucc * p y i.castSucc := fun y => by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun q => ?_
    have z0 : ∀ i : Fin (D + 1), p y i.castSucc = 0 := fun i => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 q.symm i (Finset.mem_univ _))
    have h1 := p3 y
    rw [Fin.sum_univ_castSucc] at h1
    simp only [z0, zero_smul, Finset.sum_const_zero, zero_add, Fin.snoc_last] at h1
    refine ne y ((m0 y ⬝ᵥ h' y w1) * (p y (Fin.last _) * (m0 y ⬝ᵥ h' y w0)⁻¹)) ?_
    have h2 := congrArg ((m0 y ⬝ᵥ h' y w1) • ·) h1
    simp only [nr, smul_smul] at h2
    rwa [mul_inv_cancel₀ (b3 y w1).ne', one_smul] at h2
  have qF : ∀ {X Y : S → Fin (D + 2) → ℝ}, (∀ i, (fun y => X y i) ∈ F) → (∀ i, (fun y => Y y i) ∈ F) → (fun y => ∑ i : Fin (D + 1), X y i.castSucc * Y y i.castSucc) ∈ F := fun {X Y} hX hY =>
    cls_sum hF Finset.univ (fun (i : Fin (D + 1)) y => X y i.castSucc * Y y i.castSucc) fun i _ => hF.mul _ (hX _) _ (hY _)
  refine ⟨_, hF.mul _ (qF n1 p1) _ (hF.inv _ (qF p1 p1) fun y => (pp y).ne'), fun y => ?_⟩
  have h1 : α y * ∑ i : Fin (D + 1), n y i.castSucc * p y i.castSucc = β y * ∑ i : Fin (D + 1), p y i.castSucc * p y i.castSucc := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, rel, mul_assoc]
  have hp := (pp y).ne'
  generalize (∑ i : Fin (D + 1), n y i.castSucc * p y i.castSucc) = X at h1 ⊢
  generalize (∑ i : Fin (D + 1), p y i.castSucc * p y i.castSucc) = Y at h1 hp ⊢
  rw [show X * Y⁻¹ * α y = α y * X * Y⁻¹ by ring, h1, mul_assoc, mul_inv_cancel₀ hp, mul_one]

/-- a linear map that carries lists and forms carries the frames -/
theorem mXD_lin {g h : ∀ j, V j → EV (D + 2)} {T : EV (D + 2) →ₗ[ℝ] EV (D + 2)} {l m : J → EV (D + 2)} {β : ℝ} (b0 : β ≠ 0) (hT : ∀ j z, l j ⬝ᵥ T z = β * (m j ⬝ᵥ z)) {k : ∀ j, V j → ℝ} (k0 : ∀ j v, 0 < k j v) (e : ∀ j v, T (h j v) = k j v • g j v) (h0 : ∀ j v, sgD m ⬝ᵥ h j v ≠ 0) {dm : J → ℕ} (v : ∀ j, Fin (dm j + 1) → V j) (j : J) (n : Fin (dm j + 1)) :
    T (mXD m h v j n) = β • mXD l g v j n := by
  have hs : ∀ z, sgD l ⬝ᵥ T z = β * (sgD m ⬝ᵥ z) := fun z => by
    rw [sgD_dot, sgD_dot, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hT j z
  have nn := fun j v => nr_linD b0 hs (k0 j v) (e j v) (h0 j v)
  have cc : ∀ j, T (ctD m h j) = β • ctD l g j := fun j => by
    unfold ctD; rw [map_smul, map_sum, Finset.sum_congr rfl fun v _ => nn j v, ← Finset.smul_sum, smul_comm]
  have pp : T (pD m h) = β • pD l g := by
    unfold pD; rw [map_smul, map_sum, Finset.sum_congr rfl fun j _ => cc j, ← Finset.smul_sum, smul_comm]
  refine Fin.cases ?_ (fun n => ?_) n
  · show T (ctD m h j - pD m h) = β • (ctD l g j - pD l g); rw [map_sub, cc, pp, smul_sub]
  · show T (nr _ _ _ - nr _ _ _) = β • (nr _ _ _ - nr _ _ _); rw [map_sub, nn, nn, smul_sub]

end lst

end PT4.Dw
