/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Polar

/-!
# The shape space of a 3-polytope with a 3-valent vertex is connected

For the hand proof see part (3) in `Library/LiftLemma/Polar.lean`.
-/

@[expose] public section

open Finset Matrix Relation

namespace LiftLemma

variable {I : Type}

/-- The transpose of the inverse. -/
theorem contra_map (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : ∃ a : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ), ∀ z y, a z ⬝ᵥ g y = z ⬝ᵥ y := by
  have rp : ∀ (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (z y : Fin 4 → ℝ), (fun n => z ⬝ᵥ g (Pi.single n 1)) ⬝ᵥ y = z ⬝ᵥ g y := fun g z y => by
    have : y = ∑ n, y n • (Pi.single n 1 : Fin 4 → ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [this, map_sum, dotProduct_sum]
    exact sum_congr rfl fun n _ => by rw [map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  refine ⟨
    { toFun := fun z n => z ⬝ᵥ g.symm (Pi.single n 1)
      invFun := fun z n => z ⬝ᵥ g (Pi.single n 1)
      map_add' := fun y z => by funext n; simp [add_dotProduct]
      map_smul' := fun r y => by funext n; simp [smul_dotProduct]
      left_inv := fun z => ?_
      right_inv := fun z => ?_ }, fun z y => ?_⟩
  · refine dotProduct_eq _ _ fun y => ?_
    rw [rp, rp, LinearEquiv.symm_apply_apply]
  · refine dotProduct_eq _ _ fun y => ?_
    rw [rp g.symm, rp g, LinearEquiv.apply_symm_apply]
  · show (fun n => z ⬝ᵥ g.symm (Pi.single n 1)) ⬝ᵥ g y = _
    rw [rp, LinearEquiv.symm_apply_apply]

/-- The chart in which the form `b` is the first coordinate. -/
noncomputable def ch {A : Type} (b : Fin 4 → ℝ) (y : A → Fin 4 → ℝ) (a : A) : Fin 3 → ℝ := ![y a 1 / b ⬝ᵥ y a, y a 2 / b ⬝ᵥ y a, -(y a 3 / b ⬝ᵥ y a)]

theorem chart {b : Fin 4 → ℝ} (b0 : b 0 ≠ 0) : ∃ T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ), ∀ {A : Type} (y : A → Fin 4 → ℝ) a, b ⬝ᵥ y a ≠ 0 → T (y a) = (b ⬝ᵥ y a) • um (ch b y) a := by
  refine ⟨
    { toFun := fun y => ![b ⬝ᵥ y, y 1, y 2, y 3]
      invFun := fun y => ![(y 0 - b 1 * y 1 - b 2 * y 2 - b 3 * y 3) / b 0, y 1, y 2, y 3]
      map_add' := fun y z => by funext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun r y => by funext i; fin_cases i <;> simp [dotProduct_smul]
      left_inv := fun y => by
        funext i; fin_cases i
        · simp [dotProduct, Fin.sum_univ_four]; field_simp; ring
        all_goals rfl
      right_inv := fun y => by
        funext i; fin_cases i
        · simp [dotProduct, Fin.sum_univ_four]; field_simp; ring
        all_goals rfl }, fun {A} y a h => ?_⟩
  show ![b ⬝ᵥ y a, y a 1, y a 2, y a 3] = _
  have gen : ∀ r0 r1 r2 r3 : ℝ, r0 ≠ 0 → (![r0, r1, r2, r3] : Fin 4 → ℝ) = r0 • (![1, r1 / r0, r2 / r0, - -(r3 / r0)] : Fin 4 → ℝ) := fun r0 r1 r2 r3 h => by
    funext i; fin_cases i <;> simp <;> field_simp
  exact gen _ _ _ _ h

theorem facet_of {p : I → Fin 3 → ℝ} (C : Cone (um p)) {Z : Set I} (f : Fc (um p) Z) : IsFacet p Z := by
  refine ⟨(face_iff p Z).2 f.1, fun q => ?_, fun Z' h' s => ?_⟩
  · obtain ⟨m, hm⟩ := f.2.1; exact hm (q ▸ trivial)
  · by_cases un : Z' = Set.univ
    · exact Or.inr un
    obtain ⟨_, _, a, b, c, ha, hb, hc, ab, ac, bc⟩ := id f
    have f' : Fc (um p) Z' := ⟨(face_iff p Z').1 h', by by_contra n; push Not at n; exact un (Set.eq_univ_of_forall n), a, b, c, s ha, s hb, s hc, ab, ac, bc⟩
    exact Or.inl (fc_eq C f' f ab ac bc ⟨s ha, s hb, s hc⟩ ⟨ha, hb, hc⟩)

section

variable [Fintype I] {u : I → Fin 4 → ℝ} (C : Cone u)

include C

/-- Points with the incidences of `u` are a polytope with the faces of `u`. -/
theorem real_of [Nonempty I] {w : I → Fin 3 → ℝ} {β : {H // Fc u H} → Fin 4 → ℝ} (P : Pat u (um w) β) : IsPolytope w ∧ ∀ Z, (∃ α, Exp u α Z) ↔ ∃ α, Exp (um w) α Z := by
  have C' := cone_y C P (e := ![1, 0, 0, 0]) fun k => by rw [um_val]; simp
  refine ⟨polytope_of C', same_faces C C' (fun H f => ⟨⟨β ⟨H, f⟩, fun k => (P ⟨H, f⟩ k).1, fun k => (P ⟨H, f⟩ k).2.symm⟩, f.2⟩) ?_⟩
  obtain ⟨v⟩ := ‹Nonempty I›
  obtain ⟨H, f, _⟩ := ex_facet C v
  exact ⟨H, f⟩

/-- The polar of a realization, as points in `ℝ³`. -/
theorem polar_of [Nonempty I] {w : I → Fin 3 → ℝ} {β : {H // Fc u H} → Fin 4 → ℝ} (P : Pat u (um w) β) :
    ∃ (q : {H // Fc u H} → Fin 3 → ℝ) (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (s : {H // Fc u H} → ℝ), (∀ H, 0 < s H ∧ g (β H) = s H • um q H) ∧ Cone (um q) ∧ ∀ Z, Fc (um q) Z ↔ ∃ v, Z = {H | v ∈ H.1} := by
  classical
  set b := ∑ i, um w i with hb
  have b0 : b 0 ≠ 0 := by
    have : b 0 = Fintype.card I := by rw [hb, Finset.sum_apply]; simp [um]
    rw [this]; exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have pos : ∀ H, 0 < b ⬝ᵥ β H := fun H => by
    rw [hb, sum_dotProduct]
    obtain ⟨m, hm⟩ := H.2.2.1
    exact sum_pos' (fun i _ => by rw [dotProduct_comm]; exact (P H i).1) ⟨m, mem_univ _, by rw [dotProduct_comm]; exact lt_of_le_of_ne (P H m).1 fun q => hm ((P H m).2.1 q.symm)⟩
  obtain ⟨T, hT⟩ := chart b0
  obtain ⟨a, ha⟩ := contra_map T
  have P' : Pat u (fun i => a (um w i)) (um (ch b β)) := fun H i => by
    have : um (ch b β) H ⬝ᵥ a (um w i) = (b ⬝ᵥ β H)⁻¹ * β H ⬝ᵥ um w i := by
      have := ha (um w i) (β H)
      rw [hT β H (pos H).ne', dotProduct_smul, smul_eq_mul] at this
      rw [dotProduct_comm, dotProduct_comm (β H), ← this, ← mul_assoc, inv_mul_cancel₀ (pos H).ne', one_mul]
    rw [this]
    exact ⟨mul_nonneg (inv_pos.2 (pos H)).le (P H i).1, by rw [mul_eq_zero, or_iff_right (inv_pos.2 (pos H)).ne']; exact (P H i).2⟩
  have D := cone_b C P' (e := ![1, 0, 0, 0]) fun k => by rw [um_val]; simp
  exact ⟨ch b β, T, fun H => b ⬝ᵥ β H, fun H => ⟨pos H, hT β H (pos H).ne'⟩, D, dual_facets C P' D⟩

end

/-- The cross product in `ℝ⁴`. -/
noncomputable def cp (a b c : Fin 4 → ℝ) : Fin 4 → ℝ := fun n => (Matrix.of ![a, b, c, Pi.single n 1]).det

theorem cp_val (a b c x : Fin 4 → ℝ) : cp a b c ⬝ᵥ x = (Matrix.of ![a, b, c, x]).det := by
  unfold cp
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct, Fin.succAbove, Pi.single_apply, Matrix.submatrix]
  ring

theorem cp_cont {A : Type} [TopologicalSpace A] {f g h : A → Fin 4 → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) : Continuous fun a => cp (f a) (g a) (h a) := by
  refine continuous_pi fun n => Continuous.matrix_det (continuous_pi fun i => ?_)
  fin_cases i
  exacts [hf, hg, hh, continuous_const]

/-- The form of the facet through three points that is positive at the fourth point. -/
noncomputable def ff (a b c d : Fin 4 → ℝ) : Fin 4 → ℝ := (cp a b c ⬝ᵥ d) • cp a b c

theorem ff_spec {A : Type} {y : A → Fin 4 → ℝ} (D : Cone y) {Z : Set A} (f : Fc y Z) {i j k m : A} (hi : i ∈ Z) (hj : j ∈ Z) (hk : k ∈ Z) (hm : m ∉ Z) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Exp y (ff (y i) (y j) (y k) (y m)) Z := by
  obtain ⟨α, hα⟩ := f.1
  have z : ∀ x ∈ ({i, j, k} : Set A), cp (y i) (y j) (y k) ⬝ᵥ y x = 0 := fun x hx => by
    rw [cp_val]
    rcases hx with rfl | rfl | rfl
    · exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl
  obtain ⟨c, hc⟩ := mult D hα ⟨m, hm⟩ hi hj hk ij ik jk (z i (by simp)) (z j (by simp)) (z k (by simp))
  have n : cp (y i) (y j) (y k) ⬝ᵥ y m ≠ 0 := by rw [cp_val]; exact dt_ne D f hi hj hk hm ij ik jk
  have pm : 0 < α ⬝ᵥ y m := lt_of_le_of_ne (hα.1 m) fun q => hm ((hα.2 m).2 q.symm)
  have c0 : c ≠ 0 := fun q => n (by rw [hc, q]; simp)
  have val : ∀ x, ff (y i) (y j) (y k) (y m) ⬝ᵥ y x = (c * c * α ⬝ᵥ y m) * α ⬝ᵥ y x := fun x => by
    unfold ff; rw [smul_dotProduct, hc, smul_dotProduct, smul_dotProduct]; simp only [smul_eq_mul]; ring
  have t : 0 < c * c * α ⬝ᵥ y m := mul_pos (mul_self_pos.2 c0) pm
  exact ⟨fun x => by rw [val]; exact mul_nonneg t.le (hα.1 x), fun x => by rw [val, mul_eq_zero, or_iff_right t.ne']; exact hα.2 x⟩

/-- **The shape space of a `3`-polytope with a `3`-valent vertex is connected.** Here the vertex `v0` is in three facets only. -/
theorem valent_connected [Finite I] (x : I → Fin 3 → ℝ) (Px : IsPolytope x) (v0 : I) (A B E : {H // Fc (um x) H}) (AB : A ≠ B) (AE : A ≠ E) (BE : B ≠ E) (h3 : {H : {H // Fc (um x) H} | v0 ∈ H.1} = {A, B, E}) :
    ConnectedSpace (ShapeSpace x) := by
  classical
  have := Fintype.ofFinite I
  have : Nonempty I := ⟨v0⟩
  have : Nonempty {H // Fc (um x) H} := ⟨A⟩
  have C := cone_of Px
  -- forms for each realization
  have forms : ∀ w : I → Fin 3 → ℝ, IsCombIso x w (Equiv.refl I) → ∃ β, Pat (um x) (um w) β := fun w h => by
    have := (comb_iff x w).1 h
    choose β hβ using fun H : {H // Fc (um x) H} => (this H.1).1 H.2.1
    exact ⟨β, fun H i => ⟨(hβ H).1 i, ((hβ H).2 i).symm⟩⟩
  obtain ⟨β0, P0⟩ := forms x ((comb_iff x x).2 fun _ => Iff.rfl)
  obtain ⟨xs, _, _, _, Ds, Fs⟩ := polar_of C P0
  have fs : IsFacet xs {A, B, E} := facet_of Ds ((Fs _).2 ⟨v0, h3.symm⟩)
  have con := lifted_connected xs (polytope_of (by exact Ds)) A B E AB AE BE fs
  -- the facet of a vertex in a lifted realization of the polar
  choose a b m H H1 H2 K vH v1 v2 vK aH a1 a2 bH b1 b2 mH using quad C
  have dist : ∀ v, H v ≠ H1 v ∧ H v ≠ H2 v ∧ H1 v ≠ H2 v := fun v => ⟨fun q => b1 v (q ▸ bH v), fun q => a2 v (q ▸ aH v), fun q => a2 v (q ▸ a1 v)⟩
  let φ : ({H // Fc (um x) H} → Fin 3 → ℝ) → I → Fin 4 → ℝ := fun p v => ff (um p (H v)) (um p (H1 v)) (um p (H2 v)) (um p (K v))
  have star : ∀ p ∈ Lifted xs A B E, Cone (um p) ∧ ∀ v, Fc (um p) {H | v ∈ H.1} := fun p hp =>
    ⟨cone_of hp.1.1, fun v => ⟨((comb_iff xs p).1 hp.1.2 _).1 ((Fs _).2 ⟨v, rfl⟩).1, ((Fs _).2 ⟨v, rfl⟩).2⟩⟩
  have ph : ∀ p ∈ Lifted xs A B E, ∀ v, Exp (um p) (φ p v) {H | v ∈ H.1} := fun p hp v =>
    ff_spec (star p hp).1 ((star p hp).2 v) (vH v) (v1 v) (v2 v) (vK v) (dist v).1 (dist v).2.1 (dist v).2.2
  let b' : ({H // Fc (um x) H} → Fin 3 → ℝ) → Fin 4 → ℝ := fun p => ∑ G, um p G
  have b0 : ∀ p, b' p 0 ≠ 0 := fun p => by
    have : b' p 0 = Fintype.card {H // Fc (um x) H} := by show (∑ G, um p G) 0 = _; rw [Finset.sum_apply]; simp [um]
    rw [this]; have : Nonempty {H // Fc (um x) H} := ⟨A⟩; exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have pos : ∀ p ∈ Lifted xs A B E, ∀ v, 0 < b' p ⬝ᵥ φ p v := fun p hp v => by
    show 0 < (∑ G, um p G) ⬝ᵥ φ p v
    rw [sum_dotProduct]
    exact sum_pos' (fun G _ => by rw [dotProduct_comm]; exact (ph p hp v).1 G) ⟨K v, mem_univ _, by rw [dotProduct_comm]; exact lt_of_le_of_ne ((ph p hp v).1 _) fun q => vK v (((ph p hp v).2 _).2 q.symm)⟩
  let Λ : ({H // Fc (um x) H} → Fin 3 → ℝ) → I → Fin 3 → ℝ := fun p => ch (b' p) (φ p)
  have real : ∀ p ∈ Lifted xs A B E, IsPolytope (Λ p) ∧ IsCombIso x (Λ p) (Equiv.refl I) := fun p hp => by
    obtain ⟨T, hT⟩ := chart (b0 p)
    obtain ⟨t, ht⟩ := contra_map T
    have P : Pat (um x) (um (Λ p)) fun G => t (um p G) := fun G i => by
      have e : t (um p G) ⬝ᵥ um (Λ p) i = (b' p ⬝ᵥ φ p i)⁻¹ * φ p i ⬝ᵥ um p G := by
        have := ht (um p G) (φ p i)
        rw [hT (φ p) i (pos p hp i).ne', dotProduct_smul, smul_eq_mul] at this
        rw [dotProduct_comm (φ p i), ← this, ← mul_assoc, inv_mul_cancel₀ (pos p hp i).ne', one_mul]
      have q := inv_pos.2 (pos p hp i)
      rw [e]
      exact ⟨mul_nonneg q.le ((ph p hp i).1 G), by rw [mul_eq_zero, or_iff_right q.ne']; exact ((ph p hp i).2 G).symm⟩
    obtain ⟨r1, r2⟩ := real_of C P
    exact ⟨r1, (comb_iff _ _).2 r2⟩
  have umc : ∀ G, Continuous fun p : Lifted xs A B E => um p.1 G := fun G => by
    refine continuous_pi fun n => ?_
    have c : ∀ n, Continuous fun p : Lifted xs A B E => p.1 G n := fun n => (continuous_apply n).comp ((continuous_apply G).comp continuous_subtype_val)
    fin_cases n
    exacts [continuous_const, c 0, c 1, (c 2).neg]
  have φc : ∀ v, Continuous fun p : Lifted xs A B E => φ p.1 v := fun v => by
    have k := cp_cont (umc (H v)) (umc (H1 v)) (umc (H2 v))
    exact (k.dotProduct (umc (K v))).smul k
  have bc : Continuous fun p : Lifted xs A B E => b' p.1 := continuous_finsetSum _ fun G _ => umc G
  have Λc : Continuous fun p : Lifted xs A B E => Λ p.1 := by
    refine continuous_pi fun v => continuous_pi fun n => ?_
    have c : ∀ n, Continuous fun p : Lifted xs A B E => φ p.1 v n / b' p.1 ⬝ᵥ φ p.1 v := fun n =>
      ((continuous_apply n).comp (φc v)).div (bc.dotProduct (φc v)) fun p => (pos p.1 p.2 v).ne'
    fin_cases n
    exacts [c 1, c 2, (c 3).neg]
  refine Function.Surjective.connectedSpace (f := fun p : Lifted xs A B E => (Quot.mk _ ⟨Λ p.1, real p.1 p.2⟩ : ShapeSpace x)) (fun z => ?_) (continuous_quot_mk.comp (Continuous.subtype_mk Λc _))
  obtain ⟨⟨w, Pw, xw⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨β, P⟩ := forms w xw
  obtain ⟨q, g, s, hs, Dq, Fq⟩ := polar_of C P
  have sf : ∀ Z, (∃ α, Exp (um xs) α Z) ↔ ∃ α, Exp (um q) α Z := same_faces Ds Dq (fun Z f => (Fq Z).2 ((Fs Z).1 f)) ⟨_, (Fs _).2 ⟨v0, rfl⟩⟩
  obtain ⟨f0, f1, f2, f3, fp, li, hp⟩ := normalize AB AE BE (polytope_of (by exact Dq)) (facet_of Dq ((Fq _).2 ⟨v0, h3.symm⟩))
  obtain ⟨N, hN⟩ := four_norm fp li
  set p : {H // Fc (um x) H} → Fin 3 → ℝ := _ with hpp
  change p ∈ Lifted q A B E at hp
  have hp' : p ∈ Lifted xs A B E := ⟨⟨hp.1.1, (comb_iff _ _).2 fun Z => (sf Z).trans ((comb_iff _ _).1 hp.1.2 Z)⟩, hp.2⟩
  refine ⟨⟨p, hp'⟩, (Quot.sound ?_).symm⟩
  show IsProjIso w (Λ p) (Equiv.refl I)
  obtain ⟨t, ht⟩ := contra_map (g.trans N)
  obtain ⟨T, hT⟩ := chart (b0 p)
  have e : ∀ v G, t (um w v) ⬝ᵥ um p G = (s G * f0 ⬝ᵥ um q G)⁻¹ * β G ⬝ᵥ um w v := fun v G => by
    have h1 := ht (um w v) (β G)
    have h2 : (g.trans N) (β G) = (s G * f0 ⬝ᵥ um q G) • um p G := by
      show N (g (β G)) = _
      rw [(hs G).2, map_smul, hN, smul_smul]
    rw [h2, dotProduct_smul, smul_eq_mul] at h1
    rw [dotProduct_comm (β G), ← h1, ← mul_assoc, inv_mul_cancel₀ (mul_pos (hs G).1 (fp G)).ne', one_mul]
  have cc : ∀ v, ∃ c : ℝ, 0 < c ∧ t (um w v) = c • φ p v := fun v => by
    obtain ⟨c, hc⟩ := mult (star p hp').1 (ph p hp' v) ⟨K v, vK v⟩ (vH v) (v1 v) (v2 v) (dist v).1 (dist v).2.1 (dist v).2.2 (δ := t (um w v))
      (by rw [e, (P (H v) v).2.2 (vH v), mul_zero]) (by rw [e, (P (H1 v) v).2.2 (v1 v), mul_zero]) (by rw [e, (P (H2 v) v).2.2 (v2 v), mul_zero])
    refine ⟨c, ?_, hc⟩
    have h1 : 0 < t (um w v) ⬝ᵥ um p (K v) := by
      rw [e]
      exact mul_pos (inv_pos.2 (mul_pos (hs _).1 (fp _))) (lt_of_le_of_ne (P (K v) v).1 fun q => vK v ((P (K v) v).2.1 q.symm))
    rw [hc, smul_dotProduct, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 ((ph p hp' v).1 _)
  choose c cp0 hc using cc
  refine proj_of (t.trans T) (fun v => c v * b' p ⬝ᵥ φ p v) fun v => ⟨mul_pos (cp0 v) (pos p hp' v), ?_⟩
  show T (t (um w v)) = _
  rw [hc, map_smul, hT (φ p) v (pos p hp' v).ne', smul_smul]

end LiftLemma
