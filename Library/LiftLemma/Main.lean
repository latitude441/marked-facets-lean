/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Lift

/-!
# The lift lemma: the converse, the normalization, and the theorem
-/

@[expose] public section

open Finset Matrix Relation

namespace LiftLemma

variable {I : Type}

/-- A form with a given value on the lifted points. -/
theorem um_form (p : I → Fin 3 → ℝ) (l : Fin 3 → ℝ) (v : I) : (![l 0, l 1, l 2, 1] : Fin 4 → ℝ) ⬝ᵥ um p v = ev l (p v 0) (p v 1) - p v 2 := by
  rw [um_val]; simp [ev]

theorem um_height (p : I → Fin 3 → ℝ) (v : I) : (![0, 0, 0, -1] : Fin 4 → ℝ) ⬝ᵥ um p v = p v 2 := by
  rw [um_val]; simp

/-- A lifted drawing over the web of a lifted realization is a lifted realization. -/
theorem of_fig [Fintype I] {x p0 p : I → Fin 3 → ℝ} {a b c : I} (ti : Function.Injective ![a, b, c]) (h0 : p0 ∈ Lifted x a b c) (f0 : Fc (um p0) (Set.range ![a, b, c]))
    (h : p ∈ Rl (webOf (um p0) ⟨_, f0⟩) ⟨_, f0⟩ ![a, b, c]) : p ∈ Lifted x a b c := by
  classical
  obtain ⟨⟨P0, x0⟩, fx0, in0⟩ := h0
  have C0 := cone_of P0
  have o0 := base_or fx0 fun i h1 h2 h3 => (in0 i h1 h2 h3).1
  have K := sphere_of C0 ti f0 o0
  obtain ⟨⟨fa, fb, fc⟩, l, s, G⟩ := h
  have fa : p a = ![0, 0, 0] := fa
  have fb : p b = ![1, 0, 0] := fb
  have fc : p c = ![0, 1, 0] := fc
  have hp : ∀ k, k ∉ Set.range ![a, b, c] → 0 < p k 2 := fun k hk => height_pos K.cyc G fun q => hk ((at_iff C0).1 q)
  have tz : ∀ i ∈ Set.range ![a, b, c], p i 2 = 0 := fun i hi => by
    rw [rg3] at hi; rcases hi with rfl | rfl | rfl
    exacts [by rw [fa]; rfl, by rw [fb]; rfl, by rw [fc]; rfl]
  have ex : ∀ H, Fc (um p0) H → ∃ α, Exp (um p) α H := fun H f => by
    by_cases q : (⟨H, f⟩ : {H // Fc (um p0) H}) = ⟨_, f0⟩
    · have q : H = Set.range ![a, b, c] := congrArg Subtype.val q
      subst q
      refine ⟨![0, 0, 0, -1], fun k => by rw [um_height]; exact G.low k, fun k => ?_⟩
      rw [um_height]
      exact ⟨fun hk => tz k hk, fun z => by by_contra n; exact (hp k n).ne' z⟩
    · refine ⟨![l ⟨H, f⟩ 0, l ⟨H, f⟩ 1, l ⟨H, f⟩ 2, 1], fun k => by rw [um_form]; exact sub_nonneg.2 (G.up _ k q), fun k => ?_⟩
      rw [um_form]
      exact ⟨fun hk => sub_eq_zero.2 (G.inc k ⟨H, f⟩ ((at_iff C0).2 hk)).symm, fun z => (at_iff C0).1 (contact K.cyc G q (sub_eq_zero.1 z).symm)⟩
  have C : Cone (um p) := by
    refine ⟨fun v => ?_, fun δ hδ => ?_, ![1, 0, 0, 0], fun k => by rw [um_val]; simp⟩
    · -- the sum of the forms of the facets at `v`
      choose α hα using ex
      have sep : ∀ k, k ≠ v → ∃ H, ∃ f : Fc (um p0) H, v ∈ H ∧ k ∉ H := fun k kv => by
        by_contra n; push Not at n
        obtain ⟨H, f, hv⟩ := ex_facet C0 v
        obtain ⟨j, j', _, _, jj, e, e'⟩ := two_edges C0 f hv
        have one : ∀ j, Ed (um p0) v j → k = j := fun j e => by
          obtain ⟨H1, H2, f1, f2, i1, _, i2, _, meet, _⟩ := two_facets C0 e
          exact (meet k (n H1 f1 i1) (n H2 f2 i2)).resolve_left kv
        exact jj ((one j e).symm.trans (one j' e'))
      have val : ∀ k, (∑ H : {H : {H // Fc (um p0) H} // v ∈ H.1}, α H.1.1 H.1.2) ⬝ᵥ um p k = ∑ H : {H : {H // Fc (um p0) H} // v ∈ H.1}, α H.1.1 H.1.2 ⬝ᵥ um p k := fun k => sum_dotProduct _ _ _
      refine ⟨∑ H : {H : {H // Fc (um p0) H} // v ∈ H.1}, α H.1.1 H.1.2, ?_, fun k kv => ?_⟩
      · rw [val]; exact sum_eq_zero fun H _ => ((hα H.1.1 H.1.2).2 v).1 H.2
      · rw [val]
        obtain ⟨H, f, hv, hk⟩ := sep k kv
        exact sum_pos' (fun H _ => (hα H.1.1 H.1.2).1 k) ⟨⟨⟨H, f⟩, hv⟩, mem_univ _, lt_of_le_of_ne ((hα H f).1 k) fun q => hk (((hα H f).2 k).2 q.symm)⟩
    · obtain ⟨m, hm⟩ := f0.2.1
      have e1 := hδ a; have e2 := hδ b; have e3 := hδ c; have e4 := hδ m
      rw [um_val] at e1 e2 e3 e4
      rw [fa] at e1; rw [fb] at e2; rw [fc] at e3
      simp at e1 e2 e3
      have d1 : δ 1 = 0 := by linarith
      have d2 : δ 2 = 0 := by linarith
      rw [e1, d1, d2] at e4
      have d3 : δ 3 = 0 := (mul_eq_zero.1 (by linarith : δ 3 * p m 2 = 0)).resolve_right (hp m hm).ne'
      funext i; fin_cases i; exacts [e1, d1, d2, d3]
  have sf := same_faces C0 C (fun H f => ⟨ex H f, f.2⟩) ⟨_, f0⟩
  have : Nonempty I := ⟨a⟩
  refine ⟨⟨polytope_of C, (comb_iff x p).2 fun Z => ((comb_iff x p0).1 x0 Z).trans (sf Z)⟩, ⟨?_, fb, fc⟩, fun i h1 h2 h3 => ?_⟩
  · rw [fa]; funext i; fin_cases i <;> rfl
  have hi : i ∉ Set.range ![a, b, c] := by rw [rg3]; simp [h1, h2, h3]
  have na : ¬ (webOf (um p0) ⟨_, f0⟩).At i ⟨_, f0⟩ := fun q => hi ((at_iff C0).1 q)
  have q1 := G.out' a b i (K.adj 0 1 (by decide)) (K.base 0) na
  have q2 := G.out' b c i (K.adj 1 2 (by decide)) (K.base 1) na
  have q3 := G.out' c a i (K.adj 2 0 (by decide)) (K.base 2) na
  simp [D, fa, fb, fc] at q1 q2 q3
  exact ⟨hp i hi, by linarith, by linarith, by linarith⟩

/-- Projective normalization: a polytope with the triangular facet `a b c` has a projective image that is a lifted realization. The four forms are `f1`, `f2`, `f3`, and the denominator `f0`, which is positive at all vertices. -/
theorem normalize [Finite I] {x : I → Fin 3 → ℝ} {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (P : IsPolytope x) (f : IsFacet x {a, b, c}) :
    ∃ f0 f1 f2 f3 : Fin 4 → ℝ, (∀ v, 0 < f0 ⬝ᵥ um x v) ∧ LinearIndependent ℝ ![f0, f1, f2, f3] ∧
      (fun v => ![f1 ⬝ᵥ um x v / f0 ⬝ᵥ um x v, f2 ⬝ᵥ um x v / f0 ⬝ᵥ um x v, f3 ⬝ᵥ um x v / f0 ⬝ᵥ um x v]) ∈ Lifted x a b c := by
  classical
  have C := cone_of P
  have F : Fc (um x) {a, b, c} := ⟨(face_iff x _).1 f.1, by by_contra n; push Not at n; exact f.2.1 (Set.eq_univ_of_forall n), a, b, c, by simp, by simp, by simp, ab, ac, bc⟩
  have F' : Fc (um x) {b, c, a} := by
    have : ({b, c, a} : Set I) = {a, b, c} := by ext; simp; tauto
    rw [this]; exact F
  obtain ⟨⟨_, f2, h2⟩, _, f1, h1⟩ := tri_edges C F
  obtain ⟨⟨_, g, hg⟩, _⟩ := tri_edges C F'
  obtain ⟨⟨f3, h3⟩, ⟨m, hm⟩, _⟩ := id F
  have a1 := (h1.2 a).1 (by simp); have c1 := (h1.2 c).1 (by simp)
  have a2 := (h2.2 a).1 (by simp); have b2 := (h2.2 b).1 (by simp)
  have bg := (hg.2 b).1 (by simp); have cg := (hg.2 c).1 (by simp)
  have a3 := (h3.2 a).1 (by simp); have b3 := (h3.2 b).1 (by simp); have c3 := (h3.2 c).1 (by simp)
  have p1 : ∀ i, i ≠ a → i ≠ c → 0 < f1 ⬝ᵥ um x i := fun i n n' => lt_of_le_of_ne (h1.1 i) fun q => by have := (h1.2 i).2 q.symm; simp [n, n'] at this
  have p2 : ∀ i, i ≠ a → i ≠ b → 0 < f2 ⬝ᵥ um x i := fun i n n' => lt_of_le_of_ne (h2.1 i) fun q => by have := (h2.2 i).2 q.symm; simp [n, n'] at this
  have pg : ∀ i, i ≠ b → i ≠ c → 0 < g ⬝ᵥ um x i := fun i n n' => lt_of_le_of_ne (hg.1 i) fun q => by have := (hg.2 i).2 q.symm; simp [n, n'] at this
  have p3 : ∀ i, i ∉ ({a, b, c} : Set I) → 0 < f3 ⬝ᵥ um x i := fun i n => lt_of_le_of_ne (h3.1 i) fun q => n ((h3.2 i).2 q.symm)
  have v0 : ∀ i, (f1 + f2 + g) ⬝ᵥ um x i = f1 ⬝ᵥ um x i + f2 ⬝ᵥ um x i + g ⬝ᵥ um x i := fun i => by rw [add_dotProduct, add_dotProduct]
  have pos : ∀ i, 0 < (f1 + f2 + g) ⬝ᵥ um x i := fun i => by
    rw [v0]
    have t1 := h1.1 i; have t2 := h2.1 i; have t3 := hg.1 i
    by_cases ia : i = a
    · have := pg i (ia ▸ ab) (ia ▸ ac); linarith
    · by_cases ic : i = c
      · have := p2 i ia (ic ▸ bc.symm); linarith
      · have := p1 i ia ic; linarith
  have li : LinearIndependent ℝ ![f1 + f2 + g, f1, f2, f3] := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    have ev : ∀ i, r 0 * (f1 + f2 + g) ⬝ᵥ um x i + r 1 * f1 ⬝ᵥ um x i + r 2 * f2 ⬝ᵥ um x i + r 3 * f3 ⬝ᵥ um x i = 0 := fun i => by
      have := congrArg (fun w => w ⬝ᵥ um x i) hr
      simp only [Fin.sum_univ_four, add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, Matrix.cons_val] at this ⊢
      linarith
    have e1 := ev a; have e2 := ev b; have e3 := ev c; have e4 := ev m
    rw [a1, a2, a3] at e1; rw [b2, b3] at e2; rw [c1, c3] at e3
    have r0 : r 0 = 0 := (mul_eq_zero.1 (by linarith : r 0 * (f1 + f2 + g) ⬝ᵥ um x a = 0)).resolve_right (pos a).ne'
    rw [r0] at e2 e3 e4
    have r1 : r 1 = 0 := (mul_eq_zero.1 (by linarith : r 1 * f1 ⬝ᵥ um x b = 0)).resolve_right (p1 b ab.symm bc).ne'
    have r2 : r 2 = 0 := (mul_eq_zero.1 (by linarith : r 2 * f2 ⬝ᵥ um x c = 0)).resolve_right (p2 c ac.symm bc.symm).ne'
    rw [r1, r2] at e4
    have r3 : r 3 = 0 := (mul_eq_zero.1 (by linarith : r 3 * f3 ⬝ᵥ um x m = 0)).resolve_right (p3 m hm).ne'
    intro i; fin_cases i; exacts [r0, r1, r2, r3]
  refine ⟨f1 + f2 + g, f1, f2, f3, pos, li, ?_⟩
  set f0 := f1 + f2 + g with hf0
  set p : I → Fin 3 → ℝ := fun v => ![f1 ⬝ᵥ um x v / f0 ⬝ᵥ um x v, f2 ⬝ᵥ um x v / f0 ⬝ᵥ um x v, f3 ⬝ᵥ um x v / f0 ⬝ᵥ um x v] with hp
  -- the map of the forms
  let N : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun δ => δ 0 • f0 + δ 1 • f1 + δ 2 • f2 + (-δ 3) • f3
      map_add' := fun y z => by simp only [Pi.add_apply]; module
      map_smul' := fun r y => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have Nv : ∀ δ v, N δ ⬝ᵥ um x v = f0 ⬝ᵥ um x v * δ ⬝ᵥ um p v := fun δ v => by
    have n := (pos v).ne'
    rw [um_val p]
    show (δ 0 • f0 + δ 1 • f1 + δ 2 • f2 + (-δ 3) • f3) ⬝ᵥ um x v = _
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hp, Matrix.cons_val]
    field_simp; ring
  have inj : Function.Injective N := (injective_iff_map_eq_zero N).2 fun δ h => by
    have := (Fintype.linearIndependent_iff.1 li) ![δ 0, δ 1, δ 2, -δ 3] (by
      rw [Fin.sum_univ_four]; exact h)
    have q0 := this 0; have q1 := this 1; have q2 := this 2; have q3 := this 3
    simp at q0 q1 q2 q3
    funext i; fin_cases i; exacts [q0, q1, q2, q3]
  have sur := LinearMap.injective_iff_surjective.1 inj
  have Nexp : ∀ δ Z, Exp (um x) (N δ) Z ↔ Exp (um p) δ Z := fun δ Z => by
    refine and_congr (forall_congr' fun k => ?_) (forall_congr' fun k => ?_)
    · rw [Nv, mul_nonneg_iff_of_pos_left (pos k)]
    · rw [Nv, mul_eq_zero, or_iff_right (pos k).ne']
  have sf : ∀ Z, (∃ α, Exp (um x) α Z) ↔ ∃ α, Exp (um p) α Z := fun Z =>
    ⟨fun ⟨α, h⟩ => by obtain ⟨δ, rfl⟩ := sur α; exact ⟨δ, (Nexp δ Z).1 h⟩, fun ⟨δ, h⟩ => ⟨N δ, (Nexp δ Z).2 h⟩⟩
  have C' : Cone (um p) := by
    refine ⟨fun v => ?_, fun δ hδ => ?_, ![1, 0, 0, 0], fun k => by rw [um_val]; simp⟩
    · obtain ⟨τ, t0, tp⟩ := C.vert v
      obtain ⟨δ, rfl⟩ := sur τ
      rw [Nv, mul_eq_zero, or_iff_right (pos v).ne'] at t0
      exact ⟨δ, t0, fun k hk => by have := tp k hk; rw [Nv] at this; exact pos_of_mul_pos_right this (pos k).le⟩
    · refine inj ((C.span (N δ) fun v => by rw [Nv, hδ v, mul_zero]).trans (map_zero N).symm)
  have : Nonempty I := ⟨a⟩
  refine ⟨⟨polytope_of C', (comb_iff x p).2 sf⟩, ⟨?_, ?_, ?_⟩, fun i n1 n2 n3 => ?_⟩
  · simp only [hp, a1, a2, a3, zero_div]; funext i; fin_cases i <;> rfl
  · have : f0 ⬝ᵥ um x b = f1 ⬝ᵥ um x b := by rw [v0, b2, bg]; ring
    simp only [hp, this, b2, b3, zero_div, div_self (p1 b ab.symm bc).ne']
  · have : f0 ⬝ᵥ um x c = f2 ⬝ᵥ um x c := by rw [v0, c1, cg]; ring
    simp only [hp, this, c1, c3, zero_div, div_self (p2 c ac.symm bc.symm).ne']
  · have t : (f1 ⬝ᵥ um x i) / f0 ⬝ᵥ um x i + (f2 ⬝ᵥ um x i) / f0 ⬝ᵥ um x i < 1 := by
      rw [← add_div, div_lt_one (pos i), v0]; have := pg i n2 n3; linarith
    exact ⟨div_pos (p3 i (by simp [n1, n2, n3])) (pos i), div_pos (p1 i n1 n3) (pos i), div_pos (p2 i n1 n2) (pos i), t⟩

/-- **The lift lemma.** The lifted realizations of a `3`-polytope over a triangular facet form a cell: the space is homeomorphic to `ℝ^r`. -/
theorem lift_lemma [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : IsFacet x {a, b, c}) :
    ∃ r : ℕ, Nonempty (Lifted x a b c ≃ₜ (Fin r → ℝ)) := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨g0, g1, g2, g3, _, _, h0⟩ := normalize ab ac bc P f
  set p0 : I → Fin 3 → ℝ := _ with hp0
  change p0 ∈ Lifted x a b c at h0
  have ti : Function.Injective ![a, b, c] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have F : Fc (um p0) (Set.range ![a, b, c]) := by
    rw [rg3]
    exact ⟨((comb_iff x p0).1 h0.1.2 _).1 ((face_iff x _).1 f.1), by by_contra n; push Not at n; exact f.2.1 (Set.eq_univ_of_forall n), a, b, c, by simp, by simp, by simp, ab, ac, bc⟩
  have K := sphere_of (cone_of h0.1.1) ti F (base_or h0.2.1 fun i h1 h2 h3 => (h0.2.2 i h1 h2 h3).1)
  have e : Lifted x a b c = Rl (webOf (um p0) ⟨_, F⟩) ⟨_, F⟩ ![a, b, c] := Set.ext fun p => ⟨fun h => fig_of ti h0 h F, fun h => of_fig ti h0 F h⟩
  rw [e]
  exact ⟨_, lifted_homeo K ⟨p0, fig_of ti h0 h0 F⟩⟩

/-- In particular the space is connected, and it is not empty. -/
theorem lifted_connected [Finite I] (x : I → Fin 3 → ℝ) (P : IsPolytope x) (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : IsFacet x {a, b, c}) : ConnectedSpace (Lifted x a b c) := by
  obtain ⟨r, ⟨e⟩⟩ := lift_lemma x P a b c ab ac bc f
  exact e.symm.surjective.connectedSpace e.symm.continuous

end LiftLemma
