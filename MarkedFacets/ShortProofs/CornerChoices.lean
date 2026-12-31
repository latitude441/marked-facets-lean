/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.JointChoices
public import Library.KeptFace.ParityFlag
public import Library.Polytopes.AuxHsccuts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. The joint frame map Ω of a system F_1, …, F_m is (A_j) with M_j = M_(j0) A_j. Here M_j has the columns c_j - p and the three edge vectors
of the corner of F_j, all vectors are scaled by a form σ that is positive on all F_i, σ(c_j) = σ(p) = 1, and the forms ℓ_j of the facets satisfy
ℓ_j(c_j) = 0, ℓ_i(c_j) > 0 for i ≠ j, and ℓ_i(p) > 0 for all i. Whether Ω is homotopic to one constant through admissible frame maps does not depend
on the forms ℓ_j, on σ, on the points c_j, p and on the corners. The same holds with semialgebraic data and homotopies. Linear bijections and positive
factors do not change Ω.

Linear bijections. If the forms are transported, all normalized vectors, and so all M_j, are multiplied from the left by one linear map; the factors
of the single vectors cancel in the normalization. So M_(j0)^(-1) M_j does not change. The forms ℓ_j are unique up to positive factors.

Every choice is admissible. ℓ_j(c_j - p) < 0 and ℓ_j is 0 on the edge vectors, so the columns of M_j are a basis. As in the step on directions, for i
≠ j the first columns of A_i and A_j are not positive multiples of each other.

Points and form (`move_points`). Fix σ. The conditions on c_j and on p are convex, so move them along segments to the means of the vertices
(normalized by σ); here m ≥ 2 is used. Then move the form σ along the segment to the second form and take the means again at each time. Then move the
points from the means to those of the second choice. All frames stay admissible, and the homotopy of Ω is continuous.

Change of the corners (`move_corners`). Let the columns of the corner of F_j change by an invertible 3 × 3 matrix N_j. Then M_j becomes M_j C_j with
C_j = 1 ⊕ N_j, and (A_j) becomes (C_(j0)^(-1) A_j C_j). For constant N_j this is a homeomorphism of the space of admissible frame maps, because all
first columns undergo one and the same bijection. So the property in question stays, if each N_j(y) can be deformed through invertible matrices to a
constant matrix.

Corners at the means (`cw`, `df_cw`). Let a < ab < A be the flag of a corner of F_j, and let u, v, w be the means of the vertices of ab, of A and of
F_j. Constant column operations take (a - w, u - w, v - w) to (u - a, v - a, w - a). In the corner frame this is upper triangular with a positive
diagonal, because u is an inner point of the edge, v of the 2-face and w of the body. So it deforms to the identity, and the frame (a - w, u - w, v -
w) can be used in place of the corner frame.

The barycentric subdivision (`uniq`, `cover`). The tetrahedra [a, u, v, w] of all flags cover the body and form a complex. In terms of cones: every
point of the cone over a face is a combination of the means of one flag with non-negative coefficients (take away the largest multiple of the mean of
the face that is possible; what is left is on a proper face), and the coefficients and the faces with positive coefficient are unique.

Adjacency chains (`generic`, `gallery`). Take inner points of two such cells at one place y_0. Choose them such that the segment between them avoids
all planes spanned by the means of two faces only (and the origin). Then the segment goes from cell to cell across triangles only. So any two flags
are joined by a chain in which two consecutive flags differ in one face. The face list does not depend on y, so the chain serves for all y.

Across one triangle (`across`). Two adjacent flags differ in one of the three frame vectors. The new vector is a combination of the three old ones,
and its coefficient at the old vector of this place is negative, because the opposite vertices of the two cells lie on the two sides of the common
triangle. The matrices 1 with one column changed and with negative coefficient at that place are a convex set of invertible matrices, and it contains
the reflection of that coordinate. So N_j deforms to this constant reflection along segments. A chain gives a product of such matrices, so it deforms
to a constant also (`corners`). All constructions are semialgebraic for semialgebraic data.

=== STATEMENTS
* choices_continuous_short : S any topological space, m ≥ 2 systems of facets given by regular tables. The standard choice (means of the vertices,
  corners) is a choice in the sense of `IsCh`; each choice has exactly one frame map with A_(j0) = 1, it is continuous, its matrices are invertible
  and their first columns have different directions; for two choices the one frame map is homotopic to a constant if and only if the other is; and for
  linear bijections T_y and positive factors the frame maps are the same for the transported choice. This is the statement of the paper.
* choices_semialgebraic_short : the same for a semialgebraic set S, semialgebraic choices and semialgebraic homotopies. The part on linear bijections
  and factors is stated once, in the first theorem.
No hypothesis is added. Used from the library: existence and uniqueness of the frame map, the standard choice, the invariance under transport, the
change by a similarity of the frames, and the uniqueness of the forms up to factors. The library's older comparison of corners by flips of flags is
not used here.
-/

open Module Matrix unitInterval
open PL.M5
open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Ari
open PT4.GConv (Vf rk vf_univ face_rk_lt rk_empty)
open PT4.Mk (Cov coatom inter_face)
open PT4.Jk (HCls KCls bc)

namespace MarkedFacetsShort.CornerChoices

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable

/-! ### The barycentric subdivision of one facet -/

section subdivision

variable {V : Type} [Fintype V] {x : V → EV 5} {l : EV 5}

/-- a complete flag: a vertex, an edge, a 2-face, the whole -/
structure Flg (x : V → EV 5) (F : Fin 4 → Set V) : Prop where
  vf : ∀ i, Vf x (F i)
  rk : ∀ i, rk x (F i) = i.1 + 1
  mono : ∀ i j, i ≤ j → F i ⊆ F j

/-- the mean of a face is positive for a form that is positive at one of its vertices -/
theorem mean_pos (a1 : ∀ v, 0 < l ⬝ᵥ x v) {A B : Set V} {q : EV 5} (q0 : ∀ v ∈ A, q ⬝ᵥ x v = 0) (q1 : ∀ v, v ∉ A → 0 < q ⬝ᵥ x v) (h : ¬ B ⊆ A) : 0 < q ⬝ᵥ pm l x B := by
  obtain ⟨v, hv, hn⟩ := Set.not_subset.1 h
  exact pm_pos a1 (fun v => by by_cases k : v ∈ A; exacts [(q0 v k).ge, (q1 v k).le]) ⟨v, hv, q1 v hn⟩

/-- one step of the uniqueness of the coordinates in the subdivision -/
theorem uniq_aux (a1 : ∀ v, 0 < l ⬝ᵥ x v) {F F' : Fin 4 → Set V} (h : Flg x F) (h' : Flg x F') {s s' : Fin 4 → ℝ} (p : ∀ i, 0 ≤ s i) (p' : ∀ i, 0 ≤ s' i)
    (e : ∑ i, s i • pm l x (F i) = ∑ i, s' i • pm l x (F' i)) (k : Fin 4) (D : ∀ i, k < i → s i • pm l x (F i) = s' i • pm l x (F' i)) :
    (0 < s k → 0 < s' k → F k ⊆ F' k) ∧ ((0 < s k → 0 < s' k → F k = F' k) → s k ≤ s' k) := by
  have tot : ∀ q : EV 5, (∀ i, i < k → 0 ≤ s i * (q ⬝ᵥ pm l x (F i)) - s' i * (q ⬝ᵥ pm l x (F' i))) → s k * (q ⬝ᵥ pm l x (F k)) - s' k * (q ⬝ᵥ pm l x (F' k)) ≤ 0 := fun q hq => by
    have E := congrArg (q ⬝ᵥ ·) e
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at E
    have S0 : ∑ i, (s i * (q ⬝ᵥ pm l x (F i)) - s' i * (q ⬝ᵥ pm l x (F' i))) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at S0
    have : 0 ≤ ∑ i ∈ Finset.univ.erase k, (s i * (q ⬝ᵥ pm l x (F i)) - s' i * (q ⬝ᵥ pm l x (F' i))) := Finset.sum_nonneg fun i hi => by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with c | c
      · exact hq i c
      · have := congrArg (q ⬝ᵥ ·) (D i c)
        simp only [dotProduct_smul, smul_eq_mul] at this
        rw [this, sub_self]
    linarith
  constructor
  · intro s0 s0'
    obtain ⟨q, q0, q1⟩ := fc_vf.1 (h'.vf k)
    by_contra n
    have z : ∀ i, i ≤ k → q ⬝ᵥ pm l x (F' i) = 0 := fun i hi => pm_zero fun v hv => q0 v (h'.mono i k hi hv)
    have nn : ∀ Z : Set V, 0 ≤ q ⬝ᵥ pm l x Z := fun Z => by
      by_cases k : Z ⊆ F' k
      · exact (pm_zero fun v hv => q0 v (k hv)).ge
      · exact (mean_pos a1 q0 q1 k).le
    have := tot q fun i hi => by rw [z i hi.le, mul_zero, sub_zero]; exact mul_nonneg (p i) (nn _)
    rw [z k le_rfl, mul_zero, sub_zero] at this
    exact absurd (mul_pos s0 (mean_pos a1 q0 q1 n)) (not_lt.2 this)
  · intro eq
    by_contra n
    push Not at n
    have s0 : 0 < s k := (p' k).trans_lt n
    -- a form that is not negative on the vertices, zero at the earlier means of F', positive at the mean of F k
    have : ∃ q : EV 5, (∀ v, 0 ≤ q ⬝ᵥ x v) ∧ (∀ i, i < k → q ⬝ᵥ pm l x (F' i) = 0) ∧ 0 < q ⬝ᵥ pm l x (F k) := by
      by_cases k0 : k.1 = 0
      · refine ⟨l, fun v => (a1 v).le, fun i hi => absurd (Fin.lt_def.1 hi) (by omega), ?_⟩
        have ne : (F k).Nonempty := Set.nonempty_iff_ne_empty.2 fun q => by
          have := h.rk k; rw [q, rk_empty] at this; omega
        rw [pm_one a1 ne]; exact one_pos
      · let j : Fin 4 := ⟨k.1 - 1, by omega⟩
        obtain ⟨q, q0, q1⟩ := fc_vf.1 (h'.vf j)
        refine ⟨q, fun v => by by_cases k : v ∈ F' j; exacts [(q0 v k).ge, (q1 v k).le], fun i hi => pm_zero fun v hv => q0 v (h'.mono i j (Fin.le_def.2 ?_) hv), mean_pos a1 q0 q1 fun sb => ?_⟩
        · have := Fin.lt_def.1 hi; show i.1 ≤ k.1 - 1; omega
        · have r1 := h.rk k
          have r2 := h'.rk j
          have r3 : (j : ℕ) = k.1 - 1 := rfl
          rcases sb.eq_or_ssubset with t | t
          · rw [t] at r1; omega
          · have := face_rk_lt (h.vf k) t; omega
    obtain ⟨q, qn, q0, q1⟩ := this
    have nn : ∀ Z : Set V, 0 ≤ q ⬝ᵥ pm l x Z := fun Z => by
      by_cases c : ∃ v ∈ Z, 0 < q ⬝ᵥ x v
      · exact (pm_pos a1 qn c).le
      · push Not at c; exact (pm_zero fun v hv => le_antisymm (c v hv) (qn v)).ge
    have T := tot q fun i hi => by rw [q0 i hi, mul_zero, sub_zero]; exact mul_nonneg (p i) (nn _)
    rcases (p' k).eq_or_lt with c | c
    · rw [← c, zero_mul, sub_zero] at T
      exact absurd (mul_pos s0 q1) (not_lt.2 T)
    · rw [← eq s0 c, ← sub_mul] at T
      exact absurd (mul_pos (sub_pos.2 n) q1) (not_lt.2 T)

/-- THE COORDINATES IN THE SUBDIVISION ARE UNIQUE: two positive combinations of the means of two flags that are one point have the same coefficients, and the same faces at the positive ones -/
theorem uniq (a1 : ∀ v, 0 < l ⬝ᵥ x v) {F F' : Fin 4 → Set V} (h : Flg x F) (h' : Flg x F') {s s' : Fin 4 → ℝ} (p : ∀ i, 0 ≤ s i) (p' : ∀ i, 0 ≤ s' i)
    (e : ∑ i, s i • pm l x (F i) = ∑ i, s' i • pm l x (F' i)) (i : Fin 4) : s i = s' i ∧ (0 < s i → F i = F' i) := by
  have key : ∀ k : Fin 4, (∀ i, k < i → s i = s' i ∧ (0 < s i → F i = F' i)) → s k = s' k ∧ (0 < s k → F k = F' k) := fun k D => by
    have D1 : ∀ i, k < i → s i • pm l x (F i) = s' i • pm l x (F' i) := fun i hi => by
      obtain ⟨u, w⟩ := D i hi
      rcases (p i).eq_or_lt with c | c
      · rw [← u, ← c, zero_smul, zero_smul]
      · rw [← u, w c]
    have A := uniq_aux a1 h h' p p' e k D1
    have B := uniq_aux a1 h' h p' p e.symm k fun i hi => (D1 i hi).symm
    have E : 0 < s k → 0 < s' k → F k = F' k := fun a b => (A.1 a b).antisymm (B.1 b a)
    have eq := (A.2 E).antisymm (B.2 fun a b => (E b a).symm)
    exact ⟨eq, fun a => E a (eq ▸ a)⟩
  have k3 := key 3 fun i hi => absurd hi (by omega)
  have k2 := key 2 fun i hi => by have : i = 3 := by omega
                                  rw [this]; exact k3
  have k1 := key 1 fun i hi => by have : i = 2 ∨ i = 3 := by omega
                                  rcases this with r | r <;> rw [r]; exacts [k2, k3]
  have k0 := key 0 fun i hi => by have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
                                  rcases this with r | r | r <;> rw [r]; exacts [k1, k2, k3]
  fin_cases i; exacts [k0, k1, k2, k3]

/-- the four means of a flag are independent -/
theorem flg_li (a1 : ∀ v, 0 < l ⬝ᵥ x v) {F : Fin 4 → Set V} (h : Flg x F) : LinearIndependent ℝ fun i => pm l x (F i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := (uniq a1 h h (s := fun i => max (c i) 0) (s' := fun i => max (-c i) 0) (fun i => le_max_right _ _) (fun i => le_max_right _ _) (by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]; congr 1
    rcases le_total 0 (c i) with k | k
    · rw [max_eq_left k, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right k, max_eq_left (by linarith)]; ring) i).1
  rcases le_total 0 (c i) with k | k
  · have t : max (c i) 0 = max (-c i) 0 := this
    rw [max_eq_left k, max_eq_right (by linarith)] at t; exact t
  · have t : max (c i) 0 = max (-c i) 0 := this
    rw [max_eq_right k, max_eq_left (by linarith)] at t; linarith

/-- the largest multiple of the mean of a face is taken away: what is left is on a proper face -/
theorem peel (a1 : ∀ v, 0 < l ⬝ᵥ x v) {Z : Set V} (hZ : Vf x Z) (ne : Z.Nonempty) {c : V → ℝ} (c0 : ∀ v, 0 ≤ c v) (cz : ∀ v, v ∉ Z → c v = 0) :
    ∃ (t : ℝ) (c' : V → ℝ) (W : Set V), 0 ≤ t ∧ (∀ v, 0 ≤ c' v) ∧ (∀ v, v ∉ W → c' v = 0) ∧ Vf x W ∧ W ⊂ Z ∧ t • pm l x Z + ∑ v, c' v • x v = ∑ v, c v • x v := by
  set b := pm l x Z with hb
  set z := ∑ v, c v • x v with hz
  have lz : 0 ≤ l ⬝ᵥ z := by
    rw [hz, dotProduct_sum]; exact Finset.sum_nonneg fun v _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 v) (a1 v).le
  let K : Set (ℝ × (V → ℝ)) := {p | 0 ≤ p.1 ∧ (∀ v, 0 ≤ p.2 v) ∧ (∀ v, v ∉ Z → p.2 v = 0) ∧ p.1 • b + ∑ v, p.2 v • x v = z}
  have bd : K ⊆ Set.Icc (0, 0) (l ⬝ᵥ z, fun v => (l ⬝ᵥ x v)⁻¹ * (l ⬝ᵥ z)) := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have E := congrArg (l ⬝ᵥ ·) h4
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul, hb, pm_one a1 ne, mul_one] at E
    have nn : ∀ v, 0 ≤ p.2 v * (l ⬝ᵥ x v) := fun v => mul_nonneg (h2 v) (a1 v).le
    refine ⟨⟨h1, h2⟩, ⟨?_, fun v => ?_⟩⟩
    · have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => nn v
      show p.1 ≤ _; linarith
    · have := Finset.single_le_sum (fun v _ => nn v) (Finset.mem_univ v)
      show p.2 v ≤ (l ⬝ᵥ x v)⁻¹ * (l ⬝ᵥ z)
      rw [inv_mul_eq_div, le_div_iff₀ (a1 v)]; linarith
  have cl : IsClosed K := by
    have e : K = {p | 0 ≤ p.1} ∩ ((⋂ v, {p | 0 ≤ p.2 v}) ∩ ((⋂ v, ⋂ _ : v ∉ Z, {p | p.2 v = 0}) ∩ {p : ℝ × (V → ℝ) | p.1 • b + ∑ v, p.2 v • x v = z})) := by
      ext p; simp [K]
    have cc : ∀ v, Continuous fun p : ℝ × (V → ℝ) => p.2 v := fun v => (continuous_apply v).comp continuous_snd
    rw [e]
    refine (isClosed_le continuous_const continuous_fst).inter ((isClosed_iInter fun v => isClosed_le continuous_const (cc v)).inter ((isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (cc v) continuous_const).inter (isClosed_eq ?_ continuous_const)))
    exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun v _ => (cc v).smul continuous_const)
  have cK : IsCompact K := isCompact_Icc.of_isClosed_subset cl bd
  obtain ⟨⟨t, c'⟩, ⟨t0, d0, dz, de⟩, mx⟩ := cK.exists_isMaxOn ⟨(0, c), le_rfl, c0, cz, by simp [hz]⟩ (continuous_fst.continuousOn (s := K))
  obtain ⟨a, az, ap⟩ := hZ
  have an : ∀ v, 0 ≤ a (x v) := fun v => by by_cases k : v ∈ Z; exacts [(az v k).ge, (ap v k).le]
  have ab : a b = 0 := by rw [← PT4.Dm.dv_dot]; exact pm_zero fun v hv => by rw [PT4.Dm.dv_dot]; exact az v hv
  have cZ : ∀ v, 0 < c' v → v ∈ Z := fun v hv => by by_contra n; exact hv.ne' (dz v n)
  have ex : ∃ q : Dual ℝ (EV 5), (∀ v, 0 ≤ q (x v)) ∧ (∀ v, 0 < c' v → q (x v) = 0) ∧ 0 < q b := by
    by_contra no
    push Not at no
    let ι := V ⊕ {v // 0 < c' v}
    let g : ι → EV 5 := Sum.elim x fun v => -x v.1
    let en := Fintype.equivFin ι
    obtain ⟨r, r0, re⟩ := HSCCUTS.farkas (Fintype.card ι) (fun i => g (en.symm i)) (-b) fun ψ h => by
      have h' : ∀ i, 0 ≤ ψ (g i) := fun i => by have := h (en i); rwa [en.symm_apply_apply] at this
      rw [map_neg, neg_nonneg]
      refine no ψ (fun v => h' (.inl v)) fun v hv => le_antisymm ?_ (h' (.inl v))
      have := h' (.inr ⟨v, hv⟩)
      have t : 0 ≤ ψ (-x v) := this
      rw [map_neg] at t; linarith
    let d : V → ℝ := fun v => r (en (.inl v))
    let e : V → ℝ := fun v => if k : 0 < c' v then r (en (.inr ⟨v, k⟩)) else 0
    have re' : -b = ∑ v, d v • x v - ∑ v, e v • x v := by
      have s1 : ∑ i, r i • g (en.symm i) = ∑ i, r (en i) • g i := (Equiv.sum_comp en (fun i => r i • g (en.symm i))).symm.trans (Finset.sum_congr rfl fun i _ => by simp only [en.symm_apply_apply])
      rw [re, s1, Fintype.sum_sum_type, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      have s2 : ∀ v, -(e v • x v) = if k : 0 < c' v then r (en (.inr ⟨v, k⟩)) • -x v else 0 := fun v => by
        by_cases k : 0 < c' v
        · simp [e, k]
        · simp [e, k]
      simp only [s2]
      have s3 : ∀ u : {v // 0 < c' v}, r (en (.inr u)) • g (.inr u) = (fun v => if k : 0 < c' v then r (en (.inr ⟨v, k⟩)) • -x v else 0) u.1 := fun u => by
        simp only [u.2, dite_true]; rfl
      refine (Finset.sum_congr rfl fun u _ => s3 u).trans ?_
      rw [← Finset.sum_subtype (Finset.univ.filter fun v => 0 < c' v) (fun v => by simp) (fun v => if k : 0 < c' v then r (en (.inr ⟨v, k⟩)) • -x v else 0), Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by by_cases k : 0 < c' v <;> simp [k]
    have ez : ∀ v, v ∉ Z → e v = 0 := fun v hv => by
      have : ¬ 0 < c' v := fun k => hv (cZ v k)
      simp [e, this]
    have dZ : ∀ v, v ∉ Z → d v = 0 := fun v hv => by
      have E := congrArg a re'
      rw [map_neg, ab, neg_zero, map_sub, map_sum, map_sum] at E
      simp only [map_smul, smul_eq_mul] at E
      have e0 : ∑ v, e v * a (x v) = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases k : v ∈ Z
        · rw [az v k, mul_zero]
        · rw [ez v k, zero_mul]
      rw [e0, sub_zero] at E
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (r0 _) (an v)).1 E.symm v (Finset.mem_univ v)
      exact (mul_eq_zero.1 this).resolve_right (ap v hv).ne'
    -- a small step more
    obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v, ε * e v ≤ c' v := by
      have : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ v, ε * e v ≤ c' v := by
        refine Filter.eventually_all.2 fun v => ?_
        by_cases k : 0 < c' v
        · have : Filter.Tendsto (fun ε : ℝ => ε * e v) (nhds 0) (nhds (0 * e v)) := (continuous_id.mul continuous_const).tendsto 0
          rw [zero_mul] at this
          exact ((this.eventually (gt_mem_nhds k)).filter_mono nhdsWithin_le_nhds).mono fun _ h => le_of_lt h
        · exact Filter.Eventually.of_forall fun ε => by simp [e, k, d0 v]
      obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨ε, h2, h1⟩
    have := mx (show (t + ε, fun v => c' v + ε * d v - ε * e v) ∈ K from ⟨by linarith, fun v => by have := mul_nonneg ε0.le (r0 (en (.inl v))); have := hε v; show 0 ≤ c' v + ε * r _ - ε * e v; linarith, fun v hv => by show c' v + ε * d v - ε * e v = 0; rw [show c' v = 0 from dz v hv, dZ v hv, ez v hv]; ring, by
      show (t + ε) • b + ∑ v, (c' v + ε * d v - ε * e v) • x v = z
      have de : t • b + ∑ v, c' v • x v = z := de
      have : ∑ v, (c' v + ε * d v - ε * e v) • x v = ∑ v, c' v • x v + ε • (∑ v, d v • x v - ∑ v, e v • x v) := by
        rw [smul_sub, Finset.smul_sum, Finset.smul_sum, add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by module
      rw [this, ← re', ← de]; module⟩)
    have : t + ε ≤ t := this
    linarith
  obtain ⟨q, qn, qc, qb⟩ := ex
  refine ⟨t, c', {v | (a + q) (x v) = 0}, t0, d0, fun v hv => ?_, PT4.GConv.vf_of_nonneg (a + q) fun v => add_nonneg (an v) (qn v), ⟨fun v hv => ?_, fun s => ?_⟩, de⟩
  · by_contra k
    have k : 0 < c' v := lt_of_le_of_ne (d0 v) (Ne.symm k)
    exact hv (by show a (x v) + q (x v) = 0; rw [az v (cZ v k), qc v k, add_zero])
  · by_contra k
    have h : a (x v) + q (x v) = 0 := hv
    have := ap v k; have := qn v; linarith
  · refine qb.ne' ?_
    rw [← PT4.Dm.dv_dot]
    refine pm_zero fun v hv => ?_
    have h : a (x v) + q (x v) = 0 := s hv
    rw [PT4.Dm.dv_dot]; rw [az v hv, zero_add] at h; exact h

/-- THE SUBDIVISION COVERS THE CONE: each point of the cone over a face is a combination of the means of a complete flag of the face, with coefficients that are not negative -/
theorem cover (h0 : Vf x ∅) (a1 : ∀ v, 0 < l ⬝ᵥ x v) : ∀ (k : ℕ) (Z : Set V), Vf x Z → rk x Z = k → ∀ c : V → ℝ, (∀ v, 0 ≤ c v) → (∀ v, v ∉ Z → c v = 0) →
    ∃ (f : ℕ → Set V) (s : ℕ → ℝ), (∀ i, 0 ≤ s i) ∧ f k = Z ∧ (∀ i ≤ k, Vf x (f i) ∧ rk x (f i) = i) ∧ (∀ i < k, f i ⊆ f (i + 1)) ∧ ∑ i ∈ Finset.range (k + 1), s i • pm l x (f i) = ∑ v, c v • x v := by
  intro k
  induction k with
  | zero =>
    intro Z hZ r c _ cz
    have e : Z = ∅ := by
      by_contra q
      have := face_rk_lt h0 (lt_of_le_of_ne (Set.empty_subset Z) (Ne.symm q)); omega
    refine ⟨fun _ => Z, fun _ => 0, fun _ => le_rfl, rfl, fun i hi => ⟨hZ, by show rk x Z = i; omega⟩, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    rw [Finset.sum_eq_zero fun i _ => zero_smul _ _, Finset.sum_eq_zero fun v _ => by rw [cz v (by rw [e]; exact fun h => h), zero_smul]]
  | succ k ih =>
    intro Z hZ r c c0 cz
    have ne : Z.Nonempty := Set.nonempty_iff_ne_empty.2 fun q => by rw [q, rk_empty] at r; omega
    obtain ⟨t, c', W, t0, d0, dz, hW, sW, e⟩ := peel a1 hZ ne c0 cz
    obtain ⟨H, h1, h2⟩ := coatom hZ _ W rfl hW sW
    obtain ⟨f, s, s0, fk, fr, fm, fe⟩ := ih H h2.1 (by have := h2.2.2; omega) c' d0 fun v hv => dz v fun k => hv (h1 k)
    refine ⟨Function.update f (k + 1) Z, Function.update s (k + 1) t, fun i => ?_, Function.update_self _ _ _, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · by_cases q : i = k + 1
      · rw [q, Function.update_self]; exact t0
      · rw [Function.update_of_ne q]; exact s0 i
    · by_cases q : i = k + 1
      · rw [q, Function.update_self]; exact ⟨hZ, r⟩
      · rw [Function.update_of_ne q]; exact fr i (by omega)
    · rw [Function.update_of_ne (by omega)]
      by_cases q : i = k
      · rw [q, Function.update_self, fk]; exact h2.2.1.1
      · rw [Function.update_of_ne (by omega)]; exact fm i (by omega)
    · rw [Finset.sum_range_succ, Function.update_self, Function.update_self, ← e, ← fe, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

theorem cover4 (h0 : Vf x ∅) (h4 : rk x Set.univ = 4) (a1 : ∀ v, 0 < l ⬝ᵥ x v) {c : V → ℝ} (c0 : ∀ v, 0 ≤ c v) :
    ∃ (F : Fin 4 → Set V) (s : Fin 4 → ℝ), Flg x F ∧ (∀ i, 0 ≤ s i) ∧ ∑ i, s i • pm l x (F i) = ∑ v, c v • x v := by
  obtain ⟨f, s, s0, -, fr, fm, fe⟩ := cover h0 a1 4 Set.univ (vf_univ x) h4 c c0 fun v hv => absurd (Set.mem_univ v) hv
  have mo : ∀ n i, i + n ≤ 4 → f i ⊆ f (i + n) := fun n => by
    induction n with
    | zero => intro i _; exact le_rfl
    | succ n ih => intro i hi; exact (ih i (by omega)).trans (fm (i + n) (by omega))
  refine ⟨fun i => f (i.1 + 1), fun i => s (i.1 + 1), ⟨fun i => (fr _ (by omega)).1, fun i => (fr _ (by omega)).2, fun i j hij => ?_⟩, fun i => s0 _, ?_⟩
  · have := Fin.le_def.1 hij
    have t := mo (j.1 - i.1) (i.1 + 1) (by omega)
    rwa [show i.1 + 1 + (j.1 - i.1) = j.1 + 1 by omega] at t
  · rw [← fe, Finset.sum_range_succ', Fin.sum_univ_eq_sum_range (fun i => s (i + 1) • pm l x (f (i + 1))) 4]
    have e : f 0 = ∅ := by
      by_contra q
      have := face_rk_lt h0 (lt_of_le_of_ne (Set.empty_subset (f 0)) (Ne.symm q))
      have := (fr 0 (by omega)).2; omega
    have : pm l x (f 0) = 0 := by rw [e]; unfold pm; rw [Finset.sum_eq_zero fun v _ => by simp, smul_zero]
    rw [this, smul_zero, add_zero]

/-- a positive combination of independent vectors that avoids finitely many subspaces, none of which contains all of them -/
theorem generic {κ : Type} [Fintype κ] {b : Fin 4 → EV 5} (P : κ → Submodule ℝ (EV 5)) (hP : ∀ k, ∃ i, b i ∉ P k) : ∃ s : Fin 4 → ℝ, (∀ i, 0 < s i) ∧ ∀ k, ∑ i, s i • b i ∉ P k := by
  have : ∀ k, ∃ f : Dual ℝ (EV 5), (∃ i, f (b i) ≠ 0) ∧ ∀ z ∈ P k, f z = 0 := fun k => by
    obtain ⟨i, hi⟩ := hP k
    obtain ⟨f, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
    refine ⟨f, ⟨i, h1⟩, fun z hz => ?_⟩
    have : f z ∈ (P k).map f := Submodule.mem_map_of_mem hz
    rwa [h2, Submodule.mem_bot] at this
  choose f f1 f2 using this
  let Q : κ → Polynomial ℝ := fun k => ∑ i : Fin 4, Polynomial.monomial i.1 (f k (b i))
  have Q0 : ∀ k, Q k ≠ 0 := fun k h => by
    obtain ⟨i, hi⟩ := f1 k
    have := congrArg (fun p => Polynomial.coeff p i.1) h
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun q => hj (Fin.ext q)) (fun q => absurd (Finset.mem_univ _) q), ite_eq_left rfl] at this
    exact hi this
  obtain ⟨u, u0, hu⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset (∏ k, Q k).roots.toFinset
  refine ⟨fun i => u ^ i.1, fun i => pow_pos u0 _, fun k hk => hu ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Finset.prod_ne_zero_iff.2 fun k _ => Q0 k), Polynomial.IsRoot, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [← f2 k _ hk, map_sum]
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]

/-- the closed cell of a flag -/
def cell (l : EV 5) (x : V → EV 5) (F : Fin 4 → Set V) : Set (EV 5) := {z | ∃ s : Fin 4 → ℝ, (∀ i, 0 ≤ s i) ∧ z = ∑ i, s i • pm l x (F i)}

theorem cell_closed (a1 : ∀ v, 0 < l ⬝ᵥ x v) {F : Fin 4 → Set V} (h : Flg x F) : IsClosed (cell l x F) := by
  let T : (Fin 4 → ℝ) →ₗ[ℝ] EV 5 := Fintype.linearCombination ℝ fun i => pm l x (F i)
  have inj : Function.Injective T := linearIndependent_iff_injective_fintypeLinearCombination.1 (flg_li a1 h)
  have o : IsClosed {s : Fin 4 → ℝ | ∀ i, 0 ≤ s i} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have := (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 inj)).isClosedMap _ o
  convert this using 1
  ext z; constructor
  · rintro ⟨s, s0, rfl⟩; exact ⟨s, s0, rfl⟩
  · rintro ⟨s, s0, rfl⟩; exact ⟨s, s0, rfl⟩

/-- two flags that differ in at most one face -/
def Nx (x : V → EV 5) (F F' : Fin 4 → Set V) : Prop := Flg x F ∧ Flg x F' ∧ ∃ j, ∀ i, i ≠ j → F i = F' i

/-- ADJACENCY CHAINS FROM A GENERIC SEGMENT: a segment between inner points of two cells that avoids all planes over two means passes from cell to cell across triangles only -/
theorem gallery (h0 : Vf x ∅) (h4 : rk x Set.univ = 4) (a1 : ∀ v, 0 < l ⬝ᵥ x v) {F F' : Fin 4 → Set V} (h : Flg x F) (h' : Flg x F') : Relation.ReflTransGen (Nx x) F F' := by
  by_contra no
  let P : Set V × Set V → Submodule ℝ (EV 5) := fun p => Submodule.span ℝ {pm l x p.1, pm l x p.2}
  have rP : ∀ p, finrank ℝ (P p) ≤ 2 := fun p => by
    have := finrank_span_finset_le_card (R := ℝ) ({pm l x p.1, pm l x p.2} : Finset (EV 5))
    rw [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans Finset.card_le_two
  have big : ∀ {G : Fin 4 → Set V}, Flg x G → ∀ U : Submodule ℝ (EV 5), finrank ℝ U ≤ 3 → ∃ i, pm l x (G i) ∉ U := fun {G} hG U hU => by
    by_contra q; push Not at q
    have s : Submodule.span ℝ (Set.range fun i => pm l x (G i)) ≤ U := by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact q i
    have := Submodule.finrank_mono s
    rw [finrank_span_eq_card (flg_li a1 hG), Fintype.card_fin] at this; omega
  obtain ⟨s, s0, hs⟩ := generic P fun p => big h (P p) ((rP p).trans (by norm_num))
  set z0 := ∑ i, s i • pm l x (F i) with hz0
  obtain ⟨r, r0, hr⟩ := generic (fun p => P p ⊔ Submodule.span ℝ {z0}) fun p => big h' _ (by
    have a := Submodule.finrank_add_le_finrank_add_finrank (P p) (Submodule.span ℝ {z0})
    have b : finrank ℝ (Submodule.span ℝ {z0}) ≤ 1 := by
      have q := finrank_span_finset_le_card (R := ℝ) ({z0} : Finset (EV 5))
      rw [Finset.coe_singleton] at q; exact q
    have := rP p; omega)
  set z1 := ∑ i, r i • pm l x (F' i) with hz1
  let z : ℝ → EV 5 := fun t => (1 - t) • z0 + t • z1
  have zc : Continuous z := ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have av : ∀ t p, z t ∉ P p := fun t p hz => by
    by_cases t0 : t = 0
    · refine hs p ?_; have : z t = z0 := by simp [z, t0]
      rwa [this] at hz
    · refine hr p ?_
      have e : z1 = t⁻¹ • z t + (-(t⁻¹ * (1 - t))) • z0 := by
        show z1 = t⁻¹ • ((1 - t) • z0 + t • z1) + _
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ t0]; module
      rw [e]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z0))
  -- the points of the segment are in the cone
  have pc : ∀ Z : Set V, pm l x Z = ∑ v, (if v ∈ Z then (wt Z)⁻¹ * (l ⬝ᵥ x v)⁻¹ else 0) • x v := fun Z => by
    unfold pm nr; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp [smul_smul]
  have wn : ∀ Z : Set V, 0 ≤ (wt Z)⁻¹ := fun Z => inv_nonneg.2 (Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num)
  have cn : ∀ (Z : Set V) v, 0 ≤ if v ∈ Z then (wt Z)⁻¹ * (l ⬝ᵥ x v)⁻¹ else 0 := fun Z v => by
    split_ifs; exacts [mul_nonneg (wn Z) (inv_pos.2 (a1 v)).le, le_rfl]
  have sc : ∀ (G : Fin 4 → Set V) (s : Fin 4 → ℝ), ∑ i, s i • pm l x (G i) = ∑ v, (∑ i, s i * if v ∈ G i then (wt (G i))⁻¹ * (l ⬝ᵥ x v)⁻¹ else 0) • x v := fun G s => by
    simp only [Finset.sum_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [pc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v _ => smul_smul _ _ _
  have cov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ G, Flg x G ∧ z t ∈ cell l x G := fun t ht => by
    obtain ⟨G, w, hG, w0, e⟩ := cover4 h0 h4 a1 (c := fun v => (1 - t) * (∑ i, s i * if v ∈ F i then (wt (F i))⁻¹ * (l ⬝ᵥ x v)⁻¹ else 0) + t * ∑ i, r i * if v ∈ F' i then (wt (F' i))⁻¹ * (l ⬝ᵥ x v)⁻¹ else 0) fun v =>
      add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (Finset.sum_nonneg fun i _ => mul_nonneg (s0 i).le (cn _ v))) (mul_nonneg ht.1 (Finset.sum_nonneg fun i _ => mul_nonneg (r0 i).le (cn _ v)))
    refine ⟨G, hG, w, w0, ?_⟩
    rw [e]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    show (1 - t) • z0 + t • z1 = _
    rw [hz0, hz1, sc, sc]
  let A : Set ℝ := ⋃ G : Fin 4 → Set V, ⋃ _ : Flg x G ∧ Relation.ReflTransGen (Nx x) F G, z ⁻¹' cell l x G
  let B : Set ℝ := ⋃ G : Fin 4 → Set V, ⋃ _ : Flg x G ∧ ¬ Relation.ReflTransGen (Nx x) F G, z ⁻¹' cell l x G
  have cA : IsClosed A := isClosed_iUnion_of_finite fun G => isClosed_iUnion_of_finite fun q => (cell_closed a1 q.1).preimage zc
  have cB : IsClosed B := isClosed_iUnion_of_finite fun G => isClosed_iUnion_of_finite fun q => (cell_closed a1 q.1).preimage zc
  obtain ⟨t, -, tA, tB⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) A B cA cB (fun t ht => by
      obtain ⟨G, hG, hz⟩ := cov t ht
      by_cases q : Relation.ReflTransGen (Nx x) F G
      · exact .inl (Set.mem_iUnion₂.2 ⟨G, ⟨hG, q⟩, hz⟩)
      · exact .inr (Set.mem_iUnion₂.2 ⟨G, ⟨hG, q⟩, hz⟩))
    ⟨0, ⟨le_rfl, zero_le_one⟩, Set.mem_iUnion₂.2 ⟨F, ⟨h, .refl⟩, s, fun i => (s0 i).le, by simp [z, hz0]⟩⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, Set.mem_iUnion₂.2 ⟨F', ⟨h', no⟩, r, fun i => (r0 i).le, by simp [z, hz1]⟩⟩
  obtain ⟨G, ⟨hG, q⟩, w, w0, e⟩ := Set.mem_iUnion₂.1 tA
  obtain ⟨G', ⟨hG', q'⟩, w', w0', e'⟩ := Set.mem_iUnion₂.1 tB
  have U := uniq a1 hG hG' w0 w0' (e.symm.trans e')
  -- at most one coefficient is zero
  have one : ∃ j, ∀ i, i ≠ j → 0 < w i := by
    by_contra c; push Not at c
    obtain ⟨i, -, hi⟩ := c 0
    obtain ⟨k, ki, hk⟩ := c i
    have hi := hi.antisymm (w0 i); have hk := hk.antisymm (w0 k)
    have : ∀ i k : Fin 4, k ≠ i → ∃ a b, ∀ m, m = i ∨ m = k ∨ m = a ∨ m = b := by decide
    obtain ⟨a, b, hab⟩ := this i k ki
    refine av t (G a, G b) ?_
    rw [e]
    refine Submodule.sum_mem _ fun m _ => ?_
    rcases hab m with r | r | r | r
    · rw [r, hi, zero_smul]; exact Submodule.zero_mem _
    · rw [r, hk, zero_smul]; exact Submodule.zero_mem _
    · rw [r]; exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))
    · rw [r]; exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr rfl))
  obtain ⟨j, hj⟩ := one
  exact q' (q.tail ⟨hG, hG', j, fun i hi => (U i).2 (hj i hi)⟩)

end subdivision

/-! ### Frames at the means -/

section frames

variable {S : Type} {F : Set (S → ℝ)} {G : Set (I × S → ℝ)}

/-- the second frame is the first one times a matrix that deforms through invertible matrices to a constant -/
def Jn (G : Set (I × S → ℝ)) (b b' : S → Fin 3 → EV 5) : Prop := ∃ P : S → M3, NullG G P ∧ ∀ y j, b' y j = ∑ i, P y i j • b y i

theorem Jn.trans (hG : FunCls G) {b b' b'' : S → Fin 3 → EV 5} (h : Jn G b b') (h' : Jn G b' b'') : Jn G b b'' := by
  obtain ⟨P, p, e⟩ := h; obtain ⟨Q, q, e'⟩ := h'
  exact ⟨_, nullG_mul hG p q, fun y => comb_mul (e y) (e' y)⟩

theorem Jn.symm (hG : FunCls G) {b b' : S → Fin 3 → EV 5} (h : Jn G b b') : Jn G b' b := by
  obtain ⟨P, p, e⟩ := h
  exact ⟨_, nullG_inv hG p, fun y => comb_inv (nullG_det p y) (e y)⟩

theorem Jn.of {b b' : S → Fin 3 → EV 5} (h : ∃ s, SimS G s b b') : Jn G b b' := by
  obtain ⟨s, P, p, e⟩ := h; exact ⟨P, p.nullG, e⟩

theorem jn_refl (hG : FunCls G) (b : S → Fin 3 → EV 5) : Jn G b b := by
  obtain ⟨s, -, h⟩ := Sim.refl hG b; exact .of ⟨s, h⟩

/-- the frame with the mean of the whole facet as origin -/
def cw (p : Fin 4 → EV 5) : Fin 3 → EV 5 := fun i => p i.castSucc - p 3

/-- constant column operations change the origin -/
theorem df_cw (hG : FunCls G) (p : S → Fin 4 → EV 5) : Jn G (fun y => df (p y)) fun y => cw (p y) := by
  have o := cls_one hG
  have z := cls_zero hG
  have m := hG.con (-1) isAlgebraic_one.neg
  refine ⟨fun _ => !![0, 1, 0; 0, 0, 1; -1, -1, -1], ⟨_, fun _ => !![0, 1, 0; 0, 0, 1; -1, -1, -1], fun i j => ?_, fun _ => by simp [det_fin_three], fun _ => rfl, fun _ => rfl⟩, fun y j => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [z, o, z, z, z, o, m, m, m]
  · fin_cases j <;> simp [df, cw, Fin.sum_univ_three]

variable {V : Type} [Fintype V] {L : Set (Set V)} {g : S → V → EV 5} {l : S → EV 5}

/-- a complete flag at one point is one at each point: the face list is the same -/
theorem flg_all (K : ∀ y, Fac3 L (g y)) {y0 : S} {W : Fin 4 → Set V} (h : Flg (g y0) W) (y : S) : Flg (g y) W := by
  have vf : ∀ y' Z, Vf (g y') Z ↔ Z ∈ L := fun y' Z => fc_vf.trans ((K y').ls Z)
  have v : ∀ i, Vf (g y) (W i) := fun i => (vf y _).2 ((vf y0 _).1 (h.vf i))
  have u4 : ∀ y', rk (g y') Set.univ = 4 := fun y' => by unfold rk; rw [Set.image_univ]; exact (K y').rk
  have st : ∀ i j, i < j → rk (g y) (W i) < rk (g y) (W j) := fun i j hij => by
    refine face_rk_lt (v i) (lt_of_le_of_ne (h.mono i j hij.le) fun q => ?_)
    have a := h.rk i; have b := h.rk j; rw [q] at a; have := Fin.lt_def.1 hij; omega
  have r0 : 0 < rk (g y) (W 0) := by
    have := face_rk_lt (fc_vf.2 (K y).pt) (lt_of_le_of_ne (Set.empty_subset (W 0)) fun q => by have := h.rk 0; rw [← q, rk_empty] at this; exact absurd this (by norm_num))
    exact (Nat.zero_le _).trans_lt this
  have r3 : rk (g y) (W 3) ≤ 4 := by
    rcases (Set.subset_univ (W 3)).eq_or_ssubset with t | t
    · rw [t, u4]
    · have := face_rk_lt (v 3) t; rw [u4] at this; omega
  have a := st 0 1 (by decide); have b := st 1 2 (by decide); have c := st 2 3 (by decide)
  refine ⟨v, fun i => ?_, h.mono⟩
  fin_cases i
  · show rk (g y) (W 0) = 0 + 1; omega
  · show rk (g y) (W 1) = 1 + 1; omega
  · show rk (g y) (W 2) = 2 + 1; omega
  · show rk (g y) (W 3) = 3 + 1; omega

/-- the frame of the means of a flag, with the mean of the facet as origin -/
noncomputable def mf (l : S → EV 5) (g : S → V → EV 5) (W : Fin 4 → Set V) (y : S) : Fin 3 → EV 5 := cw fun i => pm (l y) (g y) (W i)

/-- ACROSS A SHARED TRIANGLE one centred column changes, and its coefficient at the old position is negative, because the opposite vertices are on opposite sides. These changes and the reflection of that coordinate are in one convex set of invertible matrices -/
theorem across (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (lr : CV F l) (K : ∀ y, Fac3 L (g y)) (a1 : ∀ y v, 0 < l y ⬝ᵥ g y v) {W W' : Fin 4 → Set V} (H : ∀ y, Flg (g y) W) (H' : ∀ y, Flg (g y) W') {j : Fin 4} (e : ∀ i, i ≠ j → W i = W' i) : Jn G (mf l g W) (mf l g W') := by
  by_cases eq : W j = W' j
  · have : W = W' := funext fun i => by by_cases q : i = j; exacts [q ▸ eq, e i q]
    rw [this]; exact jn_refl h.hG _
  rcases isEmpty_or_nonempty S with hS | ⟨⟨y0⟩⟩
  · exact ⟨fun _ => 1, ⟨1, fun _ => 1, fun i k => by
      rw [show (fun x : I × S => (1 : M3) i k) = fun _ => if i = k then 1 else 0 from funext fun _ => Matrix.one_apply]
      split_ifs; exacts [cls_one h.hG, cls_zero h.hG], fun _ => by simp, fun _ => rfl, fun _ => rfl⟩, fun y => hS.elim y⟩
  have full : ∀ {X : Fin 4 → Set V}, Flg (g y0) X → X 3 = Set.univ := fun {X} hX => by
    by_contra q
    have a := face_rk_lt (hX.vf 3) (lt_of_le_of_ne (Set.subset_univ _) q)
    have b : rk (g y0) Set.univ = 4 := by unfold rk; rw [Set.image_univ]; exact (K y0).rk
    rw [hX.rk 3, b] at a; exact absurd a (by norm_num)
  have j3 : j ≠ 3 := fun q => eq (by rw [q, full (H y0), full (H' y0)])
  obtain ⟨j, rfl⟩ : ∃ k : Fin 3, k.castSucc = j := ⟨⟨j.1, by have : j.1 ≠ 3 := fun q => j3 (Fin.ext q); omega⟩, rfl⟩
  have pcv : ∀ X : Fin 4 → Set V, ∀ i : Fin 4, CV F fun y => pm (l y) (g y) (X i) := fun X i => by
    have := tup_cv h.hF gr lr a1 (fun n => X (Fin.ofNat 4 (n - 1))) i
    unfold tup at this
    simpa using this
  have e3 : W 3 = W' 3 := e 3 j3.symm
  have li : ∀ y, LinearIndependent ℝ (mf l g W y) := fun y => by
    have t := flg_li (a1 y) (H y)
    rw [Fintype.linearIndependent_iff] at t ⊢
    intro c hc
    have := t (fun i => if q : i.1 < 3 then c ⟨i.1, q⟩ else -∑ k, c k) (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_irrefl, dite_false, neg_smul, Finset.sum_smul]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← hc]
      exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm)
    intro i; have := this i.castSucc
    simpa using this
  obtain ⟨s, -, T⟩ := sim_col h (b := mf l g W) (b' := mf l g W') (fun i => CV.sub h.hF (pcv W _) (pcv W _)) (fun i => CV.sub h.hF (pcv W' _) (pcv W' _)) li j (fun y i hi => by
      show pm _ _ (W' i.castSucc) - pm _ _ (W' 3) = _
      rw [← e3, ← e i.castSucc fun q => hi (Fin.castSucc_injective _ q)]; rfl) (e := -1) (.inr rfl) fun y => by
    -- the coefficients of the new mean
    let p : Fin 4 → EV 5 := fun i => pm (l y) (g y) (W i)
    have t := flg_li (a1 y) (H y)
    have sp : Submodule.span ℝ (Set.range p) = Submodule.span ℝ (Set.range (g y)) :=
      Submodule.eq_of_le_of_finrank_eq (by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact pm_mem) (by rw [finrank_span_eq_card t, (K y).rk, Fintype.card_fin])
    have mem : pm (l y) (g y) (W' j.castSucc) ∈ Submodule.span ℝ (Set.range p) := by rw [sp]; exact pm_mem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 mem
    have ne : ∀ {X : Fin 4 → Set V}, Flg (g y) X → ∀ i, (X i).Nonempty := fun {X} hX i => Set.nonempty_iff_ne_empty.2 fun q => by
      have := hX.rk i; rw [q, rk_empty] at this; omega
    have c1 : ∑ i, c i = 1 := by
      have E := congrArg (l y ⬝ᵥ ·) hc
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, p, pm_one (a1 y) (ne (H' y) _), pm_one (a1 y) (ne (H y) _), mul_one] at E
      exact E
    -- opposite sides: else a point is in both cells
    have cj : c j.castSucc < 0 := by
      by_contra n; push Not at n
      let N : ℝ := 1 + ∑ i, |c i|
      have cN : ∀ i, 0 ≤ c i + N := fun i => by
        have := Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ i)
        have := neg_abs_le (c i); show 0 ≤ c i + (1 + _); linarith
      have N0 : 0 ≤ N := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (c i); show 0 ≤ 1 + _; linarith
      have := (uniq (a1 y) (H' y) (H y) (s := fun i => if i = j.castSucc then 1 else N) (s' := fun i => c i + if i = j.castSucc then 0 else N)
        (fun i => by show 0 ≤ if i = j.castSucc then (1 : ℝ) else N; split_ifs; exacts [zero_le_one, N0]) (fun i => by show 0 ≤ c i + if i = j.castSucc then (0 : ℝ) else N; split_ifs with q; exacts [by rw [q, add_zero]; exact n, cN i]) (by
          have s1 : ∀ i, (if i = j.castSucc then (1 : ℝ) else N) • pm (l y) (g y) (W' i) = (if i = j.castSucc then pm (l y) (g y) (W' i) else 0) + (if i = j.castSucc then (0 : ℝ) else N) • p i := fun i => by
            by_cases q : i = j.castSucc
            · simp [q]
            · simp only [q, ite_false, zero_add]; rw [← e i q]
          simp only [s1, Finset.sum_add_distrib, add_smul]
          rw [Finset.sum_ite_eq' Finset.univ j.castSucc fun i => pm (l y) (g y) (W' i), ite_eq_left (Finset.mem_univ _), ← hc]) j.castSucc).2 (by simp)
      exact eq this.symm
    refine ⟨fun i => c i.castSucc, ?_, by linarith⟩
    show pm (l y) (g y) (W' j.castSucc) - pm (l y) (g y) (W' 3) = ∑ i : Fin 3, c i.castSucc • (p i.castSucc - p 3)
    rw [← hc, ← e3]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [Fin.sum_univ_castSucc] at c1 ⊢
    have : ∑ i : Fin 3, c i.castSucc = 1 - c (Fin.last 3) := by linarith
    rw [this]; show _ + c 3 • p 3 - p 3 = _ - (1 - c 3) • p 3; module
  exact .of ⟨s, T⟩

/-- the frames of any two corners of one facet differ by a matrix that deforms to a constant -/
theorem corners (h : HC F G) (gr : ∀ v, CV F fun y => g y v) (lr : CV F l) (K : ∀ y, Fac3 L (g y)) (a1 : ∀ y v, 0 < l y ⬝ᵥ g y v) (y0 : S) {a b c d a' b' c' d' : V} {A B A' B' : Ft L}
    (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) (C' : Cor (fun (f : Ft L) v => v ∈ f.1) a' b' c' d' A' B') :
    Jn G (fun y => frm (l y) (g y) a b c d) fun y => frm (l y) (g y) a' b' c' d' := by
  have : Nonempty S := ⟨y0⟩
  -- the corner frame and the frame of the means of its flag: a triangular change with a positive diagonal
  have one : ∀ {a b c d : V} {A B : Ft L}, Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B → Flg (g y0) (fun i => zc a b A (i.1 + 1)) ∧ Jn G (fun y => frm (l y) (g y) a b c d) (mf l g fun i => zc a b A (i.1 + 1)) := fun {a b c d A B} C => by
    have q := cor_ch (K y0) C
    have T := fun y => flag_tr (K y) (a1 y) (ch_flag (K y) (cor_ch (K y) C))
    choose r h1 h2 _ T using T
    obtain ⟨s, -, u⟩ := tr_sim h (fun y => (K y).rk) (p := fun y => ![nr (l y) (g y) a, nr (l y) (g y) b, nr (l y) (g y) c, nr (l y) (g y) d]) (fun i => by fin_cases i <;> exact nr_cv h.hF gr lr a1 _) (tup_cv h.hF gr lr a1 (zc a b A)) (fun y => cor_tr (K y) (a1 y) C (h1 y) (h2 y)) T
    exact ⟨⟨fun i => (q.1 _ (by omega)).1, fun i => (q.1 _ (by omega)).2, fun i j hij => q.2 _ _ (by have := Fin.le_def.1 hij; omega) (by omega)⟩, (Jn.of ⟨s, u⟩).trans h.hG (df_cw h.hG _)⟩
  obtain ⟨f1, j1⟩ := one C
  obtain ⟨f2, j2⟩ := one C'
  have u4 : rk (g y0) Set.univ = 4 := by unfold rk; rw [Set.image_univ]; exact (K y0).rk
  refine j1.trans h.hG (Jn.trans h.hG ?_ (j2.symm h.hG))
  have ch := gallery (fc_vf.2 (K y0).pt) u4 (a1 y0) f1 f2
  clear f2 j2
  generalize (fun i : Fin 4 => zc a' b' A' (i.1 + 1)) = X at ch ⊢
  induction ch with
  | refl => exact jn_refl h.hG _
  | tail _ r ih =>
    obtain ⟨r1, r2, j, r3⟩ := r
    exact ih.trans h.hG (across h gr lr K a1 (flg_all K r1) (flg_all K r2) r3)

end frames

/-! ### The joint frame map -/

section joint

variable {S J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))} {G : Set (I × S → ℝ)} {g : S → ∀ j, V j → EV 5} {j0 : J} {A A' : J → S → M4}

/-- the points c_j and p move along segments to the means, the form moves along a segment and the means are taken at each time, and then the points move to those of the second choice -/
theorem move_points (hG : KCls G) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v i, (fun y => g y j v i) ∈ bc G) (K : ∀ y j, Fac3 (L j) (g y j)) {D : Dat S J V} {ρ2 : S → EV 5} {c2 : J → S → EV 5} {p2 : S → EV 5} (h : IsCh (bc G) L g D) (h' : IsCh (bc G) L g { D with ρ := ρ2, c := c2, p := p2 })
    (o : IsOm D g j0 A) (o' : IsOm { D with ρ := ρ2, c := c2, p := p2 } g j0 A') (N : NullW j0 G A) : NullW j0 G A' := by
  have P : ∀ y, PosM (g y) fun j => D.l j y := fun y => (h.ch y).pos
  have t1 := isCh_std hG.bc J2 gr K h.lF h.sF P (fun y => (h.ch y).sg) h.cor
  have t2 := isCh_std hG.bc J2 gr K h.lF h'.sF P (fun y => (h'.ch y).sg) h.cor
  obtain ⟨A1, o1, -⟩ := om_ex hG.bc gr K t1 j0
  obtain ⟨A2, o2, -⟩ := om_ex hG.bc gr K t2 j0
  have sg : ∀ {u v : S → ℝ}, u ∈ bc G → v ∈ bc G → (fun z : I × S => (1 - (z.1 : ℝ)) * u z.2 + z.1 * v z.2) ∈ G := fun hu hv =>
    hG.cls.add _ (hG.cls.mul _ (cls_sub hG.cls (cls_one hG.cls) hG.tm) _ hu) _ (hG.cls.mul _ hG.tm _ hv)
  -- segments of points for one form
  have seg : ∀ {l : J → S → EV 5} {ρ : S → EV 5} {c c3 : J → S → EV 5} {p p3 : S → EV 5} {a b c' d : ∀ j, V j} {X X' : J → S → M4}, IsCh (bc G) L g ⟨l, ρ, c, p, a, b, c', d⟩ → IsCh (bc G) L g ⟨l, ρ, c3, p3, a, b, c', d⟩ → IsOm ⟨l, ρ, c, p, a, b, c', d⟩ g j0 X → IsOm ⟨l, ρ, c3, p3, a, b, c', d⟩ g j0 X' → NullW j0 G X → NullW j0 G X' :=
    fun {l ρ c c3 p p3 a b c' d X X'} h h' o o' N => by
      refine null_fam hG gr K (E := ⟨fun j z => l j z.2, fun z => ρ z.2, fun j z => (1 - (z.1 : ℝ)) • c j z.2 + (z.1 : ℝ) • c3 j z.2, fun z => (1 - (z.1 : ℝ)) • p z.2 + (z.1 : ℝ) • p3 z.2, a, b, c', d⟩)
        ⟨h.lF, h.sF, fun j i => sg (h.cF j i) (h'.cF j i), fun i => sg (h.pF i) (h'.pF i), fun z => (h.ch z.2).seg (h'.ch z.2) z.1.2.1 z.1.2.2, h.cor⟩ h h' (fun y => ?_) (fun y => ?_) o o' N
      · funext j; simp only [Dat.M, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      · funext j; simp only [Dat.M, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
  have n1 := seg h t1 o o1 N
  -- the form moves, with the means at each time
  let τ : I × S → EV 5 := fun z => (1 - (z.1 : ℝ)) • D.ρ z.2 + (z.1 : ℝ) • ρ2 z.2
  have τ0 : ∀ z j v, 0 < τ z ⬝ᵥ g z.2 j v := fun z j v => by
    show 0 < ((1 - (z.1 : ℝ)) • D.ρ z.2 + (z.1 : ℝ) • ρ2 z.2) ⬝ᵥ g z.2 j v
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 := (h.ch z.2).sg j v; have h2 : 0 < ρ2 z.2 ⬝ᵥ g z.2 j v := (h'.ch z.2).sg j v
    rcases z.1.2.1.eq_or_lt with q | q
    · rw [← q]; simpa using h1
    · have := mul_pos q h2; have := mul_nonneg (sub_nonneg.2 z.1.2.2) h1.le; linarith
  have n2 : NullW j0 G A2 := null_fam hG gr K (E := ⟨fun j z => D.l j z.2, τ, fun j z => cs (τ z) (g z.2) j, fun z => ps (τ z) (g z.2), D.a, D.b, D.c', D.d⟩) (isCh_std hG.cls J2 (g := fun z : I × S => g z.2) (fun j v i => gr j v i) (fun z => K z.2) h.lF (fun i => sg (h.sF i) (h'.sF i)) (fun z => P z.2) τ0 h.cor)
    t1 t2 (fun y => by have e : τ (0, y) = D.ρ y := by simp [τ]
                       funext j; simp only [Dat.M, e]) (fun y => by have e : τ (1, y) = ρ2 y := by simp [τ]
                                                                    funext j; simp only [Dat.M, e]) o1 o2 n1
  exact seg t2 h' o2 o' n2

/-- other corners: M_j goes to M_j C_j with C_j = 1 + N_j, the frame map to C_{j0}^{-1} A_j C_j, and the first columns undergo one bijection for all j -/
theorem move_corners (hG : KCls G) (gr : ∀ j v i, (fun y => g y j v i) ∈ bc G) (K : ∀ y j, Fac3 (L j) (g y j)) {D : Dat S J V} {a2 b2 c2 d2 : ∀ j, V j} (h : IsCh (bc G) L g D) (h' : IsCh (bc G) L g { D with a := a2, b := b2, c' := c2, d := d2 })
    (o : IsOm D g j0 A) (o' : IsOm { D with a := a2, b := b2, c' := c2, d := d2 } g j0 A') (N : NullW j0 G A) : NullW j0 G A' := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨y0⟩⟩
  · rwa [show A' = A from funext fun j => funext fun y => hS.elim y]
  have hc : HC (bc G) G := ⟨hG.bc, hG.cls, fun _ q => q, hG.tm⟩
  have sm : ∀ j, ∃ (P : S → M3) (Q : M3) (R : I × S → M3), (∀ i k, (fun x => R x i k) ∈ G) ∧ (∀ x, (R x).det ≠ 0) ∧ (∀ y, R (0, y) = Q) ∧ (∀ y, R (1, y) = P y) ∧
      ∀ y k, frm (D.ρ y) (g y j) (a2 j) (b2 j) (c2 j) (d2 j) k = ∑ i, P y i k • frm (D.ρ y) (g y j) (D.a j) (D.b j) (D.c' j) (D.d j) i := fun j => by
    obtain ⟨B1, B2, C⟩ := h.cor j
    obtain ⟨B3, B4, C'⟩ := h'.cor j
    obtain ⟨P, ⟨Q, R, r1, r2, r3, r4⟩, e⟩ := corners hc (g := fun y => g y j) (l := D.ρ) (fun v i => gr j v i) h.sF (fun y => K y j) (fun y v => (h.ch y).sg j v) y0 C C'
    exact ⟨P, Q, R, r1, r2, r3, r4, e⟩
  choose P Q R r1 r2 r3 r4 e using sm
  obtain ⟨Kc, H, a1, a2', a3, a4, a5, a6⟩ := N
  have u0 : ∀ j x, (up (R j x)).det ≠ 0 := fun j x => by rw [up_det]; exact r2 j x
  have uu : ∀ j x, up (R j x) * (up (R j x))⁻¹ = 1 := fun j x => mul_nonsing_inv _ (u0 j x).isUnit
  have rel : ∀ j y, cm (Dat.M { D with a := a2, b := b2, c' := c2, d := d2 } g y j) = cm (D.M g y j) * up (P j y) := fun j y => cm_rel.1 fun n => by
    refine Fin.cases ?_ (fun k => ?_) n
    · rw [Fin.sum_univ_four]; simp [PL.M5.up]; rfl
    · refine (e j y k).trans ?_
      rw [Fin.sum_univ_succ (n := 3)]
      have : up (P j y) 0 k.succ = 0 := by fin_cases k <;> rfl
      rw [this, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : up (P j y) i.succ k.succ = P j y i k := by fin_cases i <;> fin_cases k <;> rfl
      rw [this]; rfl
  have eA : A' = fun j y => (up (P j0 y))⁻¹ * A j y * up (P j y) := by
    refine om_uniq K h' o' fun y j => cm_rel.2 ?_
    have r := cm_rel.1 (o y j)
    rw [rel, rel, r]
    have := uu j0 (1, y)
    rw [r4] at this
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (up (P j0 y)), this, Matrix.one_mul]
  refine ⟨fun j => (up (Q j0))⁻¹ * Kc j * up (Q j), fun j x => (up (R j0 x))⁻¹ * H j x * up (R j x), fun j a b => ?_, fun j x => ?_, fun x => ?_, fun x i j ij t t0 q => ?_, fun j y => ?_, fun j y => ?_⟩
  · have I1 := inv_F hG.cls (U := fun x => up (R j0 x)) (up_F hG.cls (r1 j0)) (u0 j0)
    have m1 : ∀ a b, (fun x => ((up (R j0 x))⁻¹ * H j x) a b) ∈ G := fun a b => by
      simp only [Matrix.mul_apply]
      exact cls_sum hG.cls Finset.univ (fun k x => (up (R j0 x))⁻¹ a k * H j x k b) fun k _ => hG.cls.mul _ (I1 a k) _ (a1 j k b)
    have : (fun x => ((up (R j0 x))⁻¹ * H j x * up (R j x)) a b) = fun x => ∑ k, ((up (R j0 x))⁻¹ * H j x) a k * up (R j x) k b := funext fun x => Matrix.mul_apply
    rw [this]
    exact cls_sum hG.cls Finset.univ (fun k x => ((up (R j0 x))⁻¹ * H j x) a k * up (R j x) k b) fun k _ => hG.cls.mul _ (m1 a k) _ (up_F hG.cls (r1 j) k b)
  · rw [Matrix.det_mul, Matrix.det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (u0 j0 x)) (a2' j x)) (u0 j x)
  · show (up (R j0 x))⁻¹ * H j0 x * up (R j0 x) = 1
    rw [a3, Matrix.mul_one]; exact nonsing_inv_mul _ (u0 j0 x).isUnit
  · refine a4 x i j ij t t0 ?_
    have q1 : (up (R j0 x))⁻¹ *ᵥ (fun a => H i x a 0) = (up (R j0 x))⁻¹ *ᵥ (t • fun a => H j x a 0) := by
      rw [mulVec_smul]
      funext k
      have := congrFun q k
      change ((up (R j0 x))⁻¹ * H i x * up (R i x)) k 0 = t * ((up (R j0 x))⁻¹ * H j x * up (R j x)) k 0 at this
      rw [up_col, up_col] at this
      exact this
    have := congrArg (up (R j0 x) *ᵥ ·) q1
    simpa only [mulVec_mulVec, uu, one_mulVec] using this
  · simp only [r3, a5]
  · rw [eA]; simp only [r4, a6]

/-- two choices, one homotopy: the forms l_j are unique up to positive factors, then the points and the form move, then the corners change -/
theorem two_choices (hG : KCls G) (J2 : 2 ≤ Fintype.card J) (gr : ∀ j v i, (fun y => g y j v i) ∈ bc G) (K : ∀ y j, Fac3 (L j) (g y j)) {D D' : Dat S J V} (h : IsCh (bc G) L g D) (h' : IsCh (bc G) L g D') (o : IsOm D g j0 A) (o' : IsOm D' g j0 A')
    (N : NullW j0 G A) : NullW j0 G A' := by
  obtain ⟨l, ρ, c, p, a, b, c', d⟩ := D
  obtain ⟨l2, ρ2, c2, p2, a2, b2, c2', d2⟩ := D'
  have h2 : IsCh (bc G) L g ⟨l, ρ2, c2, p2, a2, b2, c2', d2⟩ := ⟨h.lF, h'.sF, h'.cF, h'.pF, fun y => (h'.ch y).forms J2 (K y) (h.ch y).pos, h'.cor⟩
  have h3 : IsCh (bc G) L g ⟨l, ρ2, c2, p2, a, b, c', d⟩ := ⟨h.lF, h'.sF, h'.cF, h'.pF, h2.ch, h.cor⟩
  obtain ⟨A3, o3, -⟩ := om_ex hG.bc gr K h3 j0
  exact move_corners hG gr K h3 h2 o3 o' (move_points hG J2 gr K h h3 o o3 N)

end joint

section final

variable {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}

/-- **Step 8.b**, continuous functions. -/
theorem choices_continuous_short {S : Type} [TopologicalSpace S] (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV 5} (gc : ∀ j v i, Continuous fun y => g y j v i) (K : ∀ y j, Fac3 (L j) (g y j)) :
    ((∀ (l : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ j i, Continuous fun y => l j y i) → (∀ y, PosM (g y) fun j => l j y) → (∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') →
        IsCh {f : S → ℝ | Continuous f} L g (stdD l g a b c' d)) ∧
      ∀ D, IsCh {f : S → ℝ | Continuous f} L g D → ∃! A, IsOm D g j0 A ∧ (∀ j i n, Continuous fun y => A j y i n) ∧
        ∀ y, A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) ∧
    (∀ D D' A A', IsCh {f : S → ℝ | Continuous f} L g D → IsCh {f : S → ℝ | Continuous f} L g D' → IsOm D g j0 A → IsOm D' g j0 A' → (NullW j0 {f : I × S → ℝ | Continuous f} A ↔ NullW j0 {f : I × S → ℝ | Continuous f} A')) ∧
    ∀ (T : S → EV 5 ≃ₗ[ℝ] EV 5) (k : S → ∀ j, V j → ℝ) (g' : S → ∀ j, V j → EV 5), (∀ y j v, 0 < k y j v ∧ g' y j v = k y j v • T y (g y j v)) →
      (∀ D D', Trans T D D' → ∀ A, IsOm D' g' j0 A ↔ IsOm D g j0 A) ∧
      ∀ (l l' : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ y j z, l' j y ⬝ᵥ T y z = l j y ⬝ᵥ z) → Trans T (stdD l g a b c' d) (stdD l' g' a b c' d) := by
  have hG := PT4.JqE.ct_kcls S
  have e : bc {f : I × S → ℝ | Continuous f} = {f : S → ℝ | Continuous f} := Set.ext fun f => ⟨fun h => (show Continuous fun z : I × S => f z.2 from h).comp (Continuous.prodMk_right (0 : I)), fun h => Continuous.comp h continuous_snd⟩
  have hF := PT4.Jl.cont_cls S
  refine ⟨⟨fun l a b c' d l1 P C => isCh_stdD hF J2 gc K l1 P C, fun D h => ?_⟩, fun D D' A A' h h' o o' => ?_, fun T _ g' q => ⟨fun D D' t A => trans_om t q j0 A, fun l l' a b c' d hl => ?_⟩⟩
  · obtain ⟨A, o, c⟩ := om_ex hF gc K h j0
    exact ⟨A, ⟨o, c, fun y => om_W K h o y⟩, fun A' h' => om_uniq K h h'.1 o⟩
  · rw [← e] at h h'
    have gr : ∀ j v i, (fun y => g y j v i) ∈ bc {f : I × S → ℝ | Continuous f} := fun j v i => by rw [e]; exact gc j v i
    exact ⟨two_choices hG J2 gr K h h' o o', two_choices hG J2 gr K h' h o' o⟩
  · have t := fun y => trans_std (hl y) (q y)
    exact ⟨hl, fun y => (t y).1, fun y => (t y).2.1, fun y => (t y).2.2, rfl, rfl, rfl, rfl⟩

/-- **Step 8.b**, semialgebraic functions. -/
theorem choices_semialgebraic_short {k : Type} [Finite k] {S : Set (k → ℝ)} (hS : SAlg S) (J2 : 2 ≤ Fintype.card J) (j0 : J) {g : S → ∀ j, V j → EV 5} (gc : ∀ j v i, (fun y => g y j v i) ∈ CsF S) (K : ∀ y j, Fac3 (L j) (g y j)) :
    ((∀ (l : J → S → EV 5) (a b c' d : ∀ j, V j), (∀ j i, (fun y => l j y i) ∈ CsF S) → (∀ y, PosM (g y) fun j => l j y) → (∀ j, ∃ B B' : Ft (L j), Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c' j) (d j) B B') → IsCh (CsF S) L g (stdD l g a b c' d)) ∧
      ∀ D, IsCh (CsF S) L g D → ∃! A, IsOm D g j0 A ∧ (∀ j i n, (fun y => A j y i n) ∈ CsF S) ∧
        ∀ y, A j0 y = 1 ∧ (∀ j, (A j y).det ≠ 0) ∧ ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun k => A i y k 0) ≠ t • fun k => A j y k 0) ∧
    ∀ D D' A A', IsCh (CsF S) L g D → IsCh (CsF S) L g D' → IsOm D g j0 A → IsOm D' g j0 A' → (NullW j0 (CsG S) A ↔ NullW j0 (CsG S) A') := by
  rw [csF_eq (dn_of hS), csG_eq (dn_of hS)] at *
  have hG := PT4.Jk.cdt_kcls S
  have e : bc (CDT S) = CD S := Set.ext fun f => ⟨fun ⟨c, f', h1, h2⟩ => ⟨c.comp (Continuous.prodMk_right (0 : I)), fun z => f' (Sum.elim z fun _ => 0), by
      have q : (fun z : k → ℝ => f' (Sum.elim z fun _ => 0)) = fun z => f' fun i => (Sum.elim (fun i z => z i) (fun _ _ => (0 : ℝ)) : k ⊕ Unit → (k → ℝ) → ℝ) i z := funext fun z => congrArg f' (funext (by rintro (i | i) <;> rfl))
      rw [q]; exact h1.comp (by rintro (i | i); exacts [DF.crd _, DF.con isAlgebraic_zero]), fun y => h2 (0, y)⟩, fun h => (hc_cd S).pull f h⟩
  have hF := (hc_cd S).hF
  refine ⟨⟨fun l a b c' d l1 P C => isCh_stdD hF J2 gc K l1 P C, fun D h => ?_⟩, fun D D' A A' h h' o o' => ?_⟩
  · obtain ⟨A, o, c⟩ := om_ex hF gc K h j0
    exact ⟨A, ⟨o, c, fun y => om_W K h o y⟩, fun A' h' => om_uniq K h h'.1 o⟩
  · rw [← e] at h h'
    have gr : ∀ j v i, (fun y => g y j v i) ∈ bc (CDT S) := fun j v i => by rw [e]; exact gc j v i
    exact ⟨two_choices hG J2 gr K h h' o o', two_choices hG J2 gr K h' h o' o⟩

end final

end MarkedFacetsShort.CornerChoices
