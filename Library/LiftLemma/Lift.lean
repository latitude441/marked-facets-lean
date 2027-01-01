/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Faces

/-!
# The lift lemma

See `Library/LiftLemma/Statement.lean` for the statement, the hand proof and the fidelity note.
-/

@[expose] public section

open Finset Matrix Relation

namespace LiftLemma

/-- `v` lists the vertices of a `d`-polytope in `ℝ^d`, each of them once: the points are in convex position, and they span `ℝ^d` affinely. -/
def IsPolytope {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v

/-- `Z` is the set of the names of the vertices of a face. The empty face and the whole polytope are faces. -/
def IsFace {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ Z = {i | b + ∑ k, a k * v i k = 0}

/-- `Z` is the set of the vertices of a facet: a maximal proper face. -/
def IsFacet {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : Set V) : Prop :=
  IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ Z', IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ

/-- The bijection `σ` of the names is an isomorphism of the face lattices. -/
def IsCombIso {V W : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : W → Fin d → ℝ) (σ : V ≃ W) : Prop :=
  ∀ Z : Set V, IsFace v Z ↔ IsFace w (σ '' Z)

/-- The lifted realizations of `x`: realizations with `a`, `b`, `c` at the points `(0,0,0)`, `(1,0,0)`, `(0,1,0)`, and all other vertices strictly above the interior of this triangle. -/
def Lifted {I : Type} (x : I → Fin 3 → ℝ) (a b c : I) : Set (I → Fin 3 → ℝ) :=
  {p | (IsPolytope p ∧ IsCombIso x p (Equiv.refl I)) ∧ (p a = 0 ∧ p b = ![1, 0, 0] ∧ p c = ![0, 1, 0]) ∧
    ∀ i, i ≠ a → i ≠ b → i ≠ c → 0 < p i 2 ∧ 0 < p i 0 ∧ 0 < p i 1 ∧ p i 0 + p i 1 < 1}

variable {I : Type}

/-- The vectors in `ℝ⁴`; the sign of the last coordinate fixes the orientation. -/
def um (p : I → Fin 3 → ℝ) (v : I) : Fin 4 → ℝ := ![1, p v 0, p v 1, -p v 2]

theorem um_val (p : I → Fin 3 → ℝ) (δ : Fin 4 → ℝ) (v : I) : δ ⬝ᵥ um p v = δ 0 + δ 1 * p v 0 + δ 2 * p v 1 - δ 3 * p v 2 := by
  simp [um, dotProduct, Fin.sum_univ_four]; ring

theorem face_iff (p : I → Fin 3 → ℝ) (Z : Set I) : IsFace p Z ↔ ∃ α, Exp (um p) α Z := by
  constructor
  · rintro ⟨b, a, h, rfl⟩
    have e : ∀ i, (![b, a 0, a 1, -a 2] : Fin 4 → ℝ) ⬝ᵥ um p i = b + ∑ k, a k * p i k := fun i => by rw [um_val, Fin.sum_univ_three]; simp; ring
    exact ⟨![b, a 0, a 1, -a 2], fun i => by rw [e]; exact h i, fun i => by rw [e]; rfl⟩
  · rintro ⟨α, h1, h2⟩
    have e : ∀ i, α 0 + ∑ k, (![α 1, α 2, -α 3] : Fin 3 → ℝ) k * p i k = α ⬝ᵥ um p i := fun i => by rw [um_val, Fin.sum_univ_three]; simp; ring
    exact ⟨α 0, ![α 1, α 2, -α 3], fun i => by rw [e]; exact h1 i, Set.ext fun i => by rw [h2 i, Set.mem_ofPred_eq, e]⟩

theorem comb_iff (x p : I → Fin 3 → ℝ) : IsCombIso x p (Equiv.refl I) ↔ ∀ Z, (∃ α, Exp (um x) α Z) ↔ ∃ α, Exp (um p) α Z := by
  unfold IsCombIso
  refine forall_congr' fun Z => ?_
  rw [Equiv.coe_refl, Set.image_id, face_iff, face_iff]

theorem lin3 (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (y : Fin 3 → ℝ) : f y = f (Pi.single 0 1) * y 0 + f (Pi.single 1 1) * y 1 + f (Pi.single 2 1) * y 2 := by
  have : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • (Pi.single 2 1 : Fin 3 → ℝ) := by
    funext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]; ring

theorem cone_of [Finite I] {p : I → Fin 3 → ℝ} (h : IsPolytope p) : Cone (um p) := by
  refine ⟨fun v => ?_, fun δ hδ => ?_, ![1, 0, 0, 0], fun k => by rw [um_val]; simp⟩
  · have nm := convexIndependent_iff_notMem_convexHull_sdiff.1 h.2 v Set.univ
    have fin : (p '' (Set.univ \ {v})).Finite := Set.toFinite _
    obtain ⟨f, r, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (fin.isClosed_convexHull (𝕜 := ℝ)) nm
    have e := lin3 f.toLinearMap
    have q : ∀ k, (![f (p v), -f (Pi.single 0 1), -f (Pi.single 1 1), f (Pi.single 2 1)] : Fin 4 → ℝ) ⬝ᵥ um p k = f (p v) - f (p k) := fun k => by
      have := e (p k)
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [um_val, this]; simp; ring
    refine ⟨_, by rw [q, sub_self], fun k hk => ?_⟩
    rw [q]
    have := h1 (p k) (subset_convexHull ℝ _ ⟨k, ⟨trivial, hk⟩, rfl⟩)
    linarith
  · let S : AffineSubspace ℝ (Fin 3 → ℝ) :=
      { carrier := {y | δ 0 + δ 1 * y 0 + δ 2 * y 1 - δ 3 * y 2 = 0}
        smul_vsub_vadd_mem' := fun c p1 p2 p3 h1 h2 h3 => by
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 h3 ⊢
          linear_combination c * h1 - c * h2 + h3 }
    have le : affineSpan ℝ (Set.range p) ≤ S := affineSpan_le.2 (by
      rintro _ ⟨v, rfl⟩
      have := hδ v
      rw [um_val] at this; exact this)
    have all : ∀ y : Fin 3 → ℝ, δ 0 + δ 1 * y 0 + δ 2 * y 1 - δ 3 * y 2 = 0 := fun y => le (h.1 ▸ AffineSubspace.mem_top ℝ _ y)
    have a0 := all 0; have a1 := all ![1, 0, 0]; have a2 := all ![0, 1, 0]; have a3 := all ![0, 0, 1]
    simp at a0 a1 a2 a3
    funext i; fin_cases i
    · exact a0
    · show δ 1 = 0; linarith
    · show δ 2 = 0; linarith
    · show δ 3 = 0; linarith

theorem polytope_of [Nonempty I] {p : I → Fin 3 → ℝ} (C : Cone (um p)) : IsPolytope p := by
  constructor
  · rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (Set.range_nonempty p)]
    by_contra n
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    obtain ⟨v0⟩ := ‹Nonempty I›
    have c : ∀ v, f (p v) = f (p v0) := fun v => by
      have := hf (vsub_mem_vectorSpan ℝ (Set.mem_range_self v) (Set.mem_range_self v0))
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub] at this; linarith
    have z := C.span ![-f (p v0), f (Pi.single 0 1), f (Pi.single 1 1), -f (Pi.single 2 1)] fun v => by
      rw [um_val]; have := lin3 f (p v); rw [c v] at this; simp; linarith
    have z1 := congrFun z 1; have z2 := congrFun z 2; have z3 := congrFun z 3
    simp at z1 z2 z3
    exact f0 (LinearMap.ext fun y => by rw [lin3 f y, z1, z2, z3]; simp)
  · refine convexIndependent_iff_notMem_convexHull_sdiff.2 fun v s hv => ?_
    obtain ⟨τ, t0, tp⟩ := C.vert v
    have cv : Convex ℝ {y : Fin 3 → ℝ | 0 < τ 0 + τ 1 * y 0 + τ 2 * y 1 - τ 3 * y 2} := fun y hy z hz a b ha hb ab => by
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hz ⊢
      have e : τ 0 + τ 1 * (a * y 0 + b * z 0) + τ 2 * (a * y 1 + b * z 1) - τ 3 * (a * y 2 + b * z 2) = a * (τ 0 + τ 1 * y 0 + τ 2 * y 1 - τ 3 * y 2) + b * (τ 0 + τ 1 * z 0 + τ 2 * z 1 - τ 3 * z 2) := by
        linear_combination (-τ 0) * ab
      rw [e]
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at ab; rw [ab]; linarith
      · have := mul_pos ha hy; have := mul_nonneg hb hz.le; linarith
    have := convexHull_min (fun y hy => by
      obtain ⟨k, hk, rfl⟩ := hy
      have := tp k hk.2; rw [um_val] at this; exact this) cv hv
    rw [um_val] at t0
    have this : 0 < τ 0 + τ 1 * p v 0 + τ 2 * p v 1 - τ 3 * p v 2 := this
    linarith

theorem dt_um (p : I → Fin 3 → ℝ) (l : Fin 3 → ℝ) {i j k : I} (hi : p i 2 = ev l (p i 0) (p i 1)) (hj : p j 2 = ev l (p j 0) (p j 1)) (hk : p k 2 = ev l (p k 0) (p k 1)) (m : I) :
    dt (um p) i j k m = D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1) * (ev l (p m 0) (p m 1) - p m 2) := by
  unfold dt um
  rw [hi, hj, hk]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix, ev, D]
  ring

theorem dt_ne {u : I → Fin 4 → ℝ} (C : Cone u) {H : Set I} (f : Fc u H) {i j k m : I} (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H) (hm : m ∉ H) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : dt u i j k m ≠ 0 := by
  obtain ⟨⟨α, hα⟩, _⟩ := f
  have li := indep4 C hα hi hj hk hm ij ik jk
  have := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of ![u i, u j, u k, u m])).1 li
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero

theorem rg3 (a b c : I) : Set.range ![a, b, c] = ({a, b, c} : Set I) := by
  ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩; fin_cases d <;> simp
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The orientation at the base triangle. -/
theorem base_or {p : I → Fin 3 → ℝ} {a b c : I} (fx : p a = 0 ∧ p b = ![1, 0, 0] ∧ p c = ![0, 1, 0]) (up : ∀ i, i ≠ a → i ≠ b → i ≠ c → 0 < p i 2) : Or (um p) (Set.range ![a, b, c]) b a := by
  rw [rg3]
  refine ⟨by simp, by simp, fun k hk k1 k2 m hm => ?_⟩
  have kc : k = c := by rcases hk with r | r | r; exacts [absurd r k2, absurd r k1, r]
  subst kc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm
  have := up m hm.1 hm.2.1 hm.2.2
  rw [dt_um p 0 (by rw [fx.2.1]; simp [ev]) (by rw [fx.1]; simp [ev]) (by rw [fx.2.2]; simp [ev])]
  simp [D, ev, fx.1, fx.2.1, fx.2.2, this]

theorem mem3 {a b c i : I} (h : i ∉ Set.range ![a, b, c]) : i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  rw [rg3] at h; simpa [not_or] using h

/-- A lifted realization gives a lifted drawing over the web of another one. -/
theorem fig_of [Fintype I] {x p0 p : I → Fin 3 → ℝ} {a b c : I} (ti : Function.Injective ![a, b, c]) (h0 : p0 ∈ Lifted x a b c) (h : p ∈ Lifted x a b c) (f0 : Fc (um p0) (Set.range ![a, b, c])) :
    p ∈ Rl (webOf (um p0) ⟨_, f0⟩) ⟨_, f0⟩ ![a, b, c] := by
  classical
  obtain ⟨⟨P0, x0⟩, fx0, in0⟩ := h0
  obtain ⟨⟨P, xp⟩, fx, inp⟩ := h
  have C0 := cone_of P0
  have C := cone_of P
  have sf : ∀ Z, (∃ α, Exp (um p0) α Z) ↔ ∃ α, Exp (um p) α Z := fun Z => ((comb_iff x p0).1 x0 Z).symm.trans ((comb_iff x p).1 xp Z)
  have o0 := base_or fx0 fun i h1 h2 h3 => (in0 i h1 h2 h3).1
  have o := base_or fx fun i h1 h2 h3 => (inp i h1 h2 h3).1
  have K := sphere_of C0 ti f0 o0
  have fc : ∀ H, Fc (um p0) H → Fc (um p) H := fun H f => ⟨(sf H).1 f.1, f.2⟩
  have e10 : Ed (um p0) b a := K.adj 1 0 (by decide)
  have oa := orient_agree C0 C sf f0 e10 o0 o
  have f0' := fc _ f0
  have tz : ∀ i ∈ Set.range ![a, b, c], p i 2 = 0 := fun i hi => by
    rw [rg3] at hi; rcases hi with rfl | rfl | rfl
    exacts [by rw [fx.1]; rfl, by rw [fx.2.1]; rfl, by rw [fx.2.2]; rfl]
  -- the facet functions
  have ex : ∀ H : {H // Fc (um p0) H}, ∃ l : Fin 3 → ℝ, (H = ⟨_, f0⟩ → l = 0) ∧ (∀ v ∈ H.1, p v 2 = ev l (p v 0) (p v 1)) ∧ (H ≠ ⟨_, f0⟩ → ∀ v, v ∉ H.1 → p v 2 < ev l (p v 0) (p v 1)) := fun H => by
    by_cases hH : H = ⟨_, f0⟩
    · subst hH
      exact ⟨0, fun _ => rfl, fun v hv => by rw [tz v hv]; simp [ev], fun q => absurd rfl q⟩
    have fH := fc _ H.2
    have hne : H.1 ≠ Set.range ![a, b, c] := fun q => hH (Subtype.ext q)
    obtain ⟨⟨α, hα⟩, _, i1, i2, i3, h1, h2, h3, n1, n2, n3⟩ := id fH
    obtain ⟨k, hk, kT⟩ : ∃ k ∈ H.1, k ∉ Set.range ![a, b, c] := by
      by_contra n; push Not at n
      exact hne (fc_eq C fH f0' n1 n2 n3 ⟨h1, h2, h3⟩ ⟨n _ h1, n _ h2, n _ h3⟩)
    obtain ⟨k1, k2, k3⟩ := mem3 kT
    obtain ⟨Z, X, Y, XY⟩ := inp k k1 k2 k3
    have va := hα.1 a; have vb := hα.1 b; have vc := hα.1 c
    have nz : ¬ (α ⬝ᵥ um p a = 0 ∧ α ⬝ᵥ um p b = 0 ∧ α ⬝ᵥ um p c = 0) := fun q =>
      hne (fc_eq C fH f0' (a := a) (b := b) (c := c) (fun r => by simpa using ti (a₁ := 0) (a₂ := 1) r) (fun r => by simpa using ti (a₁ := 0) (a₂ := 2) r) (fun r => by simpa using ti (a₁ := 1) (a₂ := 2) r)
        ⟨(hα.2 _).2 q.1, (hα.2 _).2 q.2.1, (hα.2 _).2 q.2.2⟩ (by rw [rg3]; simp))
    have vk := (hα.2 k).1 hk
    rw [um_val] at va vb vc vk nz
    rw [um_val, um_val] at nz
    rw [fx.1] at va nz; rw [fx.2.1] at vb nz; rw [fx.2.2] at vc nz
    simp at va vb vc nz
    have a3 : 0 < α 3 := by
      have pos : 0 < (1 - p k 0 - p k 1) * α 0 + p k 0 * (α 0 + α 1) + p k 1 * (α 0 + α 2) := by
        have t1 := mul_nonneg (by linarith : 0 ≤ 1 - p k 0 - p k 1) va
        have t2 := mul_nonneg X.le vb
        have t3 := mul_nonneg Y.le vc
        by_contra q
        have z1 := (mul_eq_zero.1 (by linarith : (1 - p k 0 - p k 1) * α 0 = 0)).resolve_left (by linarith)
        have z2 := (mul_eq_zero.1 (by linarith : p k 0 * (α 0 + α 1) = 0)).resolve_left X.ne'
        have z3 := (mul_eq_zero.1 (by linarith : p k 1 * (α 0 + α 2) = 0)).resolve_left Y.ne'
        exact nz z1 z2 z3
      have : 0 < α 3 * p k 2 := by linarith
      exact pos_of_mul_pos_left this Z.le
    have val : ∀ v, ev ![α 0 / α 3, α 1 / α 3, α 2 / α 3] (p v 0) (p v 1) - p v 2 = (α ⬝ᵥ um p v) / α 3 := fun v => by
      rw [um_val]; unfold ev; simp; field_simp
    refine ⟨![α 0 / α 3, α 1 / α 3, α 2 / α 3], fun q => absurd q hH, fun v hv => ?_, fun _ v hv => ?_⟩
    · have := val v; rw [(hα.2 v).1 hv, zero_div] at this; linarith
    · have := val v
      have q : 0 < (α ⬝ᵥ um p v) / α 3 := div_pos (lt_of_le_of_ne (hα.1 v) fun q => hv ((hα.2 v).2 q.symm)) a3
      linarith
  choose l lz lon loff using ex
  have trip : ∀ (H : {H // Fc (um p0) H}) i j k, i ∈ H.1 → j ∈ H.1 → k ∈ H.1 → i ≠ j → i ≠ k → j ≠ k → D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1) ≠ 0 := fun H i j k hi hj hk ij ik jk q => by
    obtain ⟨m, hm⟩ := H.2.2.1
    have := dt_ne C (fc _ H.2) hi hj hk hm ij ik jk
    rw [dt_um p (l H) (lon H i hi) (lon H j hj) (lon H k hk) m, q, zero_mul] at this
    exact this rfl
  have js : ∀ i j, ∃ s : ℝ, Ed (um p0) i j → ∀ X Y, ev (l ((webOf (um p0) ⟨_, f0⟩).L j i)) X Y - ev (l ((webOf (um p0) ⟨_, f0⟩).L i j)) X Y = s * D (fun i => p i 0) (fun i => p i 1) i j X Y := fun i j => by
    by_cases e : Ed (um p0) i j
    · have o1 := L_or C0 (F0 := ⟨_, f0⟩) e
      have o2 := L_or C0 (F0 := ⟨_, f0⟩) e.symm
      set H := (webOf (um p0) ⟨_, f0⟩).L i j
      set G := (webOf (um p0) ⟨_, f0⟩).L j i
      obtain ⟨k, hk, k1, k2⟩ := ex_third H.2 i j
      have dn := trip H i j k o1.1 o1.2.1 hk e.1 k1.symm k2.symm
      refine ⟨ev (l G - l H) (p k 0) (p k 1) / D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1), fun _ X Y => ?_⟩
      set s := ev (l G - l H) (p k 0) (p k 1) / D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1) with hs
      have z : l G - l H + (-s) • Dc (fun i => p i 0) (fun i => p i 1) i j = 0 := by
        refine ev_zero dn ?_ ?_ ?_
        · rw [ev_add, ev_Dc, D_self.1, ev_sub, ← lon G i o2.2.1, ← lon H i o1.1]; ring
        · rw [ev_add, ev_Dc, D_self.2, ev_sub, ← lon G j o2.1, ← lon H j o1.2.1]; ring
        · rw [ev_add, ev_Dc, neg_mul, hs, div_mul_cancel₀ _ dn, add_neg_cancel]
      have := congrArg (fun e => ev e X Y) z
      simp only [ev_add, ev_Dc, ev_sub] at this
      have z0 : ev 0 X Y = 0 := by simp [ev]
      rw [z0] at this; linarith
    · exact ⟨0, fun q => absurd q e⟩
  choose s hs using js
  have third' : ∀ i j, Ed (um p0) i j → (webOf (um p0) ⟨_, f0⟩).L i j ≠ ⟨_, f0⟩ → ∀ k ∈ ((webOf (um p0) ⟨_, f0⟩).L i j).1, k ≠ i → k ≠ j → 0 < D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1) := fun i j e n k hk k1 k2 => by
    have o1 := L_or C0 (F0 := ⟨_, f0⟩) e
    have o1' := oa _ (Subtype.property _) i j e o1
    obtain ⟨m, hm⟩ := (Subtype.property ((webOf (um p0) ⟨_, f0⟩).L i j)).2.1
    have := o1'.2.2 k hk k1 k2 m hm
    rw [dt_um p (l _) (lon _ i o1.1) (lon _ j o1.2.1) (lon _ k hk) m] at this
    exact pos_of_mul_pos_left this (sub_pos.2 (loff _ n m hm)).le
  have outv : ∀ i j k, Ed (um p0) i j → (webOf (um p0) ⟨_, f0⟩).L j i = ⟨_, f0⟩ → 0 ≤ D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1) ∧ (k ∉ Set.range ![a, b, c] → 0 < D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1)) := fun i j k e r => by
    have pos : k ∉ Set.range ![a, b, c] → 0 < D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1) := fun kT => by
      obtain ⟨k1, k2, k3⟩ := mem3 kT
      obtain ⟨Z, X, Y, XY⟩ := inp k k1 k2 k3
      rcases K.only i j e r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [D, fx.1, fx.2.1, fx.2.2] <;> linarith
    refine ⟨?_, pos⟩
    by_cases kT : k ∈ Set.range ![a, b, c]
    · rw [rg3] at kT
      rcases K.only i j e r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases kT with rfl | rfl | rfl <;> simp [D, fx.1, fx.2.1, fx.2.2]
    · exact (pos kT).le
  have z3 : ∀ i, 0 ≤ p i 2 := fun i => by
    by_cases iT : i ∈ Set.range ![a, b, c]
    · rw [tz i iT]
    · obtain ⟨k1, k2, k3⟩ := mem3 iT; exact (inp i k1 k2 k3).1.le
  refine ⟨⟨?_, fx.2.1, fx.2.2⟩, l, s, fun i j e X Y => hs i j e X Y, fun i H hi => lon H i ((at_iff C0).1 hi), lz _ rfl, fun i j e n1 n2 => ?_, fun i j k e r => (outv i j k e r).1,
    fun i j k e r n => (outv i j k e r).2 fun q => n ((at_iff C0).2 q), fun H i j k hi hj hk ij ik jk => trip H i j k ((at_iff C0).1 hi) ((at_iff C0).1 hj) ((at_iff C0).1 hk) ij ik jk, fun i j k e n hk => ?_, fun H k n => ?_, z3⟩
  · show p a = _; rw [fx.1]; funext i; fin_cases i <;> rfl
  · obtain ⟨k, hk, k1, k2⟩ := ex_third (Subtype.property ((webOf (um p0) ⟨_, f0⟩).L i j)) i j
    have d := third' i j e n1 k hk k1 k2
    have o1 := L_or C0 (F0 := ⟨_, f0⟩) e
    have o2 := L_or C0 (F0 := ⟨_, f0⟩) (Ed.symm e)
    have nk : k ∉ ((webOf (um p0) ⟨_, f0⟩).L j i).1 := fun q => by
      have := fc_eq C0 (Subtype.property ((webOf (um p0) ⟨_, f0⟩).L i j)) (Subtype.property ((webOf (um p0) ⟨_, f0⟩).L j i)) (Ed.symm e).1.symm k1.symm k2.symm ⟨o1.1, o1.2.1, hk⟩ ⟨o2.2.1, o2.1, q⟩
      exact or_anti (Subtype.property _) o1 (this ▸ o2)
    have j1 := hs i j e (p k 0) (p k 1)
    have v1 := loff _ n2 k nk
    rw [← lon _ k hk] at j1
    have : 0 < s i j * D (fun i => p i 0) (fun i => p i 1) i j (p k 0) (p k 1) := by rw [← j1]; linarith
    exact pos_of_mul_pos_left this d.le
  · have hk := (at_iff C0).1 hk
    by_cases k1 : k = i
    · rw [k1]; exact (D_self (X := fun i => p i 0) (Y := fun i => p i 1)).1.ge
    by_cases k2 : k = j
    · rw [k2]; exact (D_self (X := fun i => p i 0) (Y := fun i => p i 1)).2.ge
    exact (third' i j e n k hk k1 k2).le
  · by_cases hk : k ∈ H.1
    · exact (lon H k hk).le
    · exact (loff H n k hk).le

end LiftLemma
