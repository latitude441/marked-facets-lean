/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.StarProjection

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 10, part (3) of the proof of (∗): a large constant for the second end

HAND PROOF. Let `φ = (q₀, q₁, q)` be the form of a facet of the slab other than the ends, so `φ(α p₀ + β p₁ + z) = α q₀ + β q₁ + ⟨q, z⟩`.
(1) `q₁ > 0`. On the second end `φ(p₁ + z) = q₁ + ⟨q, z⟩ ≥ 0`. As `0` is an inner point of `D'`, `q₁ ≥ 0`. If `q₁ = 0`, take `z = -ε q` in `D'` with a small `ε > 0`: then `-ε |q|² ≥ 0`, so `q = 0`. So `φ` is `0` on the whole second end,
it is a multiple of the form of this end, and the facet is the second end, a contradiction.
(2) The numbers `q₁(y)` and `q₀(y)` are continuous on the compact space `S`, and there are finitely many facets. So there is `s₀ > 0` with `q₀ < s q₁` for all `y`, all these facets and all `s ≥ s₀`.
(3) The linear bijection `α p₀ + β p₁ + z ↦ α p₀ + (β/s) p₁ + z` takes the vertex `p₁ + d'` to a positive multiple of `p₁ + s d'`, and it fixes the vertices `p₀ + d`. The image of the slab is a slab from `D` to `sD'` with the same table,
and its facet forms are `(q₀, s q₁, q)`. For the facets other than the ends `q₀ < s q₁` is (10.1).

The reader saw the Lean statement without its proof and compared it with the text of the paper; SAME, STRONGER and WEAKER are the result.
Reader: `enlarge_second_end` SAME.
-/

open Matrix Filter Topology Set
open PT4.Dm (EV Pol)
open PL.M6.Change (SlabGrow pt)

namespace MarkedFacets.Remarks.Projection

/-- the forms of the image under `stretch s` -/
noncomputable def pull (s : ℝ) (q : EV 5) : EV 5 := pt (q 0) (s * q 1) (low q)

theorem pull_dot {s : ℝ} (s0 : s ≠ 0) (q u : EV 5) : pull s q ⬝ᵥ stretch s u = q ⬝ᵥ u := by
  rw [pull, stretch, dot_pt]
  simp only [dotProduct, Fin.sum_univ_five, Fin.sum_univ_three, pt, low, vecCons, Fin.cons_zero, Fin.cons_succ, Fin.cons_one]
  have : s * q 1 * (u 1 / s) = q 1 * u 1 := by field_simp
  have e2 : (2 : Fin 5) = (0 : Fin 3).succ.succ := rfl
  have e3 : (3 : Fin 5) = (1 : Fin 3).succ.succ := rfl
  have e4 : (4 : Fin 5) = (2 : Fin 3).succ.succ := rfl
  rw [e2, e3, e4]; linear_combination this

/-- `stretch s` as a linear bijection -/
noncomputable def stretchE {s : ℝ} (s0 : s ≠ 0) : EV 5 ≃ₗ[ℝ] EV 5 where
  toFun := stretch s
  invFun := stretch s⁻¹
  map_add' u v := ext5 (by simp [stretch, pt]) (by simp [stretch, pt, add_div]) (by funext k; simp [stretch, pt, low])
  map_smul' r u := ext5 (by simp [stretch, pt]) (by simp [stretch, pt, mul_div_assoc]) (by funext k; simp [stretch, pt, low])
  left_inv u := ext5 (by simp [stretch, pt]) (by simp [stretch, pt, s0]) (by funext k; simp [stretch, pt, low])
  right_inv u := ext5 (by simp [stretch, pt]) (by simp [stretch, pt, s0]) (by funext k; simp [stretch, pt, low])

/-- Step (1): an affine function that is `≥ 0` on a body with the inner point `0` and is `0` at `0` is `0`. -/
theorem flat_of_inner {A : Type} {P : A → EV 3} (h0 : (0 : EV 3) ∈ interior (convexHull ℝ (range P))) {a : ℝ} {q : EV 3} (h : ∀ v, 0 ≤ a + q ⬝ᵥ P v) : 0 < a ∨ (a = 0 ∧ q = 0) := by
  have H : ∀ z ∈ convexHull ℝ (range P), 0 ≤ a + q ⬝ᵥ z := by
    refine convexHull_min (t := {z | 0 ≤ a + q ⬝ᵥ z}) (by rintro _ ⟨v, rfl⟩; exact h v) ?_
    intro x hx y hy b c b0 c0 bc
    simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
    have : a + (b * (q ⬝ᵥ x) + c * (q ⬝ᵥ y)) = b * (a + q ⬝ᵥ x) + c * (a + q ⬝ᵥ y) := by linear_combination (-a) * bc
    rw [this]; exact add_nonneg (mul_nonneg b0 hx) (mul_nonneg c0 hy)
  have a0 : 0 ≤ a := by simpa using H 0 (interior_subset h0)
  rcases lt_or_eq_of_le a0 with p | p
  · exact .inl p
  refine .inr ⟨p.symm, ?_⟩
  have c : Tendsto (fun e : ℝ => (-e) • q) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun e : ℝ => (-e) • q := by fun_prop
    have := this.tendsto 0
    simp only [neg_zero, zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨e, he, e0⟩ := ((c.eventually (mem_interior_iff_mem_nhds.1 h0)).and self_mem_nhdsWithin).exists
  have k := H _ he
  rw [← p, zero_add, dotProduct_smul, smul_eq_mul] at k
  have e0' : 0 < e := e0
  have qq : q ⬝ᵥ q = 0 := le_antisymm (by nlinarith) (by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  exact dotProduct_self_eq_zero.1 qq

/-- **Section 10, part (3): the second end is multiplied by a large constant.**

PRINTED: "If we multiply the second end by a constant s, this value is multiplied by s, and the value at p_0 stays. So (10.1) holds for large s."

HAND PROOF: (1) to (3) of the first comment of the file.

FIDELITY. The hypotheses are a slab over `S` from `D` to `D'` in the coordinates `α p₀ + β p₁ + z`, without (10.1): `F` is the family of 4-polytopes with one table, `v0` and `v1` give the vertices of the two ends, `m0` and `m1` the forms of the ends, and `z0`, `z1` say that the ends have no other
vertices. `h0` says that `0` is an inner point of `D' y`; in the print `0` is the centre of the second end. The conclusion is `SlabGrow`, the slab of Step 10.a with (10.1), from `D` to `sD'`, for every `s ≥ s₀` and with one `s₀` for all `y`. `S` is any compact space, as in Section 10. No published theorem is assumed. -/
theorem enlarge_second_end {S V V' W Φ : Type} [TopologicalSpace S] [CompactSpace S] [Fintype W] [Fintype Φ] {D : S → V → EV 3} {D' : S → V' → EV 3} {x : S → W → EV 5} {m : S → Φ → EV 5} {Z : Φ → W → Prop} {e : V → W} {e' : V' → W} {f0 f1 : Φ}
    (F : PT4.Jl.Fam {f : S → ℝ | Continuous f} x m Z) (v0 : ∀ y v, x y (e v) = pt 1 0 (D y v)) (v1 : ∀ y v, x y (e' v) = pt 0 1 (D' y v)) (m0 : ∀ y, m y f0 = pt 0 1 0) (m1 : ∀ y, m y f1 = pt 1 0 0)
    (z0 : ∀ w, Z f0 w ↔ ∃ v, w = e v) (z1 : ∀ w, Z f1 w ↔ ∃ v, w = e' v) (i0 : Function.Injective e) (i1 : Function.Injective e') (h0 : ∀ y, (0 : EV 3) ∈ interior (convexHull ℝ (range (D' y)))) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, s₀ ≤ s → SlabGrow D fun y v => s • D' y v := by
  classical
  have q1 : ∀ y f, f ≠ f1 → 0 < m y f 1 := fun y f hf => by
    have nn : ∀ v, 0 ≤ m y f 1 + low (m y f) ⬝ᵥ D' y v := fun v => by
      have := (F.pol y).nn f (e' v)
      rw [v1, dot_pt] at this; simpa [low, dotProduct] using this
    rcases flat_of_inner (h0 y) nn with p | ⟨p, q⟩
    · exact p
    exfalso
    obtain ⟨c, hc⟩ := (F.pol y).kf f1 (m y f) fun w hw => by
      obtain ⟨v, rfl⟩ := (z1 w).1 ((F.tab y f1 w).1 hw)
      rw [v1, dot_pt, p]
      have : ∀ k : Fin 3, m y f k.succ.succ = 0 := fun k => congrFun q k
      simp [this]
    exact hf ((F.pol y).jf f1 f c hc)
  have B : ∀ f, ∃ b : ℝ, f ≠ f1 → ∀ y, m y f 0 ≤ b * m y f 1 := fun f => by
    by_cases hf : f = f1
    · exact ⟨0, fun h => absurd hf h⟩
    have c : Continuous fun y => m y f 0 / m y f 1 := (F.lr f 0).div (F.lr f 1) fun y => (q1 y f hf).ne'
    obtain ⟨b, hb⟩ := (isCompact_range c).bddAbove
    exact ⟨b, fun _ y => (div_le_iff₀ (q1 y f hf)).1 (hb ⟨y, rfl⟩)⟩
  choose b hb using B
  refine ⟨1 + ∑ f, |b f|, by have := Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => abs_nonneg (b f); linarith, fun s hs => ?_⟩
  have bs : ∀ f, b f < s := fun f => by
    have := Finset.single_le_sum (f := fun f => |b f|) (fun f _ => abs_nonneg _) (Finset.mem_univ f)
    have := le_abs_self (b f); linarith
  have s0 : 0 < s := by have := Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => abs_nonneg (b f); linarith
  have f01 : f0 ≠ f1 ∨ IsEmpty S := by
    by_cases ne : Nonempty S
    · obtain ⟨y⟩ := ne
      refine .inl fun h => ?_
      have := congrFun ((m0 y).symm.trans ((congrArg (m y) h).trans (m1 y))) 0
      simp [pt] at this
    · exact .inr (not_nonempty_iff.1 ne)
  let k : W → ℝ := fun w => if Z f1 w then s else 1
  let a : Φ → ℝ := fun f => if f = f0 then s⁻¹ else 1
  have k0 : ∀ w, 0 < k w := fun w => by by_cases h : Z f1 w <;> simp [k, h, s0]
  have a0 : ∀ f, 0 < a f := fun f => by by_cases h : f = f0 <;> simp [a, h, s0]
  have ends : ∀ (_ : S) w, Z f1 w → ¬ Z f0 w := fun y w h h' => by
    obtain ⟨v, rfl⟩ := (z1 w).1 h; obtain ⟨v', h'⟩ := (z0 _).1 h'
    have := congrFun ((v1 y v).symm.trans ((congrArg (x y) h').trans (v0 y v'))) 0
    simp [pt] at this
  have dot : ∀ y f w, (a f • pull s (m y f)) ⬝ᵥ (k w • stretch s (x y w)) = a f * (k w * (m y f ⬝ᵥ x y w)) := fun y f w => by
    rw [smul_dotProduct, dotProduct_smul, pull_dot s0.ne', smul_eq_mul, smul_eq_mul]
  refine ⟨W, Φ, inferInstance, inferInstance, fun y w => k w • stretch s (x y w), fun y f => a f • pull s (m y f), Z, e, e', f0, f1, ⟨fun y => ?_, fun y f w => ?_, fun w i => ?_, fun f i => ?_⟩, fun y v => ?_, fun y v => ?_, fun y => ?_, fun y => ?_, z0, z1, i0, i1, fun y f n0 n1 => ?_⟩
  · exact PT4.Jl.pol_scale (PT4.Jl.pol_lin (F.pol y) (stretchE s0.ne') (pull s) (pull_dot s0.ne')) k0 a0
  · rw [dot, ← F.tab y f w]; simp [(a0 f).ne', (k0 w).ne']
  · have c : ∀ i, Continuous fun y => x y w i := F.xr w
    refine continuous_const.mul ?_
    show Continuous fun y => pt (x y w 0) (x y w 1 / s) (low (x y w)) i
    refine Fin.cases (c 0) (fun j => Fin.cases ((c 1).div_const s) (fun l => c l.succ.succ) j) i
  · have c : ∀ i, Continuous fun y => m y f i := F.lr f
    refine continuous_const.mul ?_
    show Continuous fun y => pt (m y f 0) (s * m y f 1) (low (m y f)) i
    refine Fin.cases (c 0) (fun j => Fin.cases (continuous_const.mul (c 1)) (fun l => c l.succ.succ) j) i
  · have : ¬ Z f1 (e v) := fun h => ends y _ h ((z0 _).2 ⟨v, rfl⟩)
    show k (e v) • stretch s (x y (e v)) = _
    rw [show k (e v) = 1 from ite_eq_right this, one_smul, v0]
    exact ext5 (by simp [stretch, pt]) (by simp [stretch, pt]) (by funext l; simp [stretch, pt, low])
  · show k (e' v) • stretch s (x y (e' v)) = _
    rw [show k (e' v) = s from ite_eq_left ((z1 _).2 ⟨v, rfl⟩), v1]
    exact ext5 (by simp [stretch, pt]) (by simp [stretch, pt, s0.ne']) (by funext l; simp [stretch, pt, low])
  · show a f0 • pull s (m y f0) = _
    rw [show a f0 = s⁻¹ from ite_eq_left rfl, m0]
    exact ext5 (by simp [pull, pt]) (by simp [pull, pt, s0.ne']) (by funext l; simp [pull, pt, low])
  · have n : f1 ≠ f0 := fun h => f01.elim (fun g => g h.symm) fun g => g.false y
    show a f1 • pull s (m y f1) = _
    rw [show a f1 = 1 from ite_eq_right n, m1, one_smul]
    exact ext5 (by simp [pull, pt]) (by simp [pull, pt]) (by funext l; simp [pull, pt, low])
  · show (a f • pull s (m y f)) ⬝ᵥ pt 1 0 0 < (a f • pull s (m y f)) ⬝ᵥ pt 0 1 0
    rw [show a f = 1 from ite_eq_right n0, one_smul, dot_pt, dot_pt]
    have h1 := hb f n1 y
    have h2 := mul_lt_mul_of_pos_right (bs f) (q1 y f n1)
    simp only [pull, pt, vecCons, Fin.cons_zero, Fin.cons_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_one, add_zero, zero_add]
    linarith

end MarkedFacets.Remarks.Projection
