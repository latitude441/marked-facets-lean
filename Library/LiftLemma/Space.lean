/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Solve

/-!
# The space of lifted drawings is the space of weights

=== HAND PROOF
For each weight `w` the drawing of `Solve.lean` satisfies all clauses of `Fig` but the weak inequalities (`mkFig`); noncollapse gives the clause `tri`. By `Contact` and `Exact` the weak inequalities imply
the strict ones. So the set of the weights with a lifted drawing is closed (weak form) and open (strict form) in the convex set `Om`; it is everything if it is not empty (`all_fig`). Conversely a drawing gives its stress; `cancel` gives equilibrium, and the uniqueness of the
harmonic extension, of the three base stresses and of the facet functions gives back the drawing (`recover`).
-/

@[expose] public section

open Relation Finset Matrix

namespace LiftLemma

variable {I Φ : Type} [Fintype I] {W : Web I Φ} {F0 : Φ} {t : Fin 3 → I}

theorem exists_aff {X Y : I → ℝ} {i j k : I} (d : D X Y i j (X k) (Y k) = 0) : ∃ e : Fin 3 → ℝ, e ≠ 0 ∧ ev e (X i) (Y i) = 0 ∧ ev e (X j) (Y j) = 0 ∧ ev e (X k) (Y k) = 0 := by
  by_cases h : X j = X i ∧ Y j = Y i
  · by_cases h' : X k = X i ∧ Y k = Y i
    · refine ⟨![-X i, 1, 0], fun q => by simpa using congrFun q 1, ?_, ?_, ?_⟩ <;> simp [ev, h, h']
    · refine ⟨Dc X Y i k, fun q => h' ?_, ?_, ?_, ?_⟩
      · have q1 := congrFun q 1; have q2 := congrFun q 2
        simp [Dc] at q1 q2; constructor <;> linarith
      · rw [ev_Dc]; exact D_self.1
      · rw [ev_Dc, h.1, h.2]; exact D_self.1
      · rw [ev_Dc]; exact D_self.2
  · refine ⟨Dc X Y i j, fun q => h ?_, ?_, ?_, ?_⟩
    · have q1 := congrFun q 1; have q2 := congrFun q 2
      simp [Dc] at q1 q2; constructor <;> linarith
    · rw [ev_Dc]; exact D_self.1
    · rw [ev_Dc]; exact D_self.2
    · rw [ev_Dc]; exact d

/-- The planar position. -/
noncomputable def px (t : Fin 3 → I) (w : I → I → ℝ) : I → ℝ := sol t (unit3 1) w
/-- The planar position. -/
noncomputable def py (t : Fin 3 → I) (w : I → I → ℝ) : I → ℝ := sol t (unit3 2) w

theorem harm_ev {w : I → I → ℝ} {X Y : I → ℝ} (hx : Harm w t X) (hy : Harm w t Y) (e : Fin 3 → ℝ) : Harm w t fun v => ev e (X v) (Y v) := fun i hi => by
  have a := hx i hi; have b := hy i hi
  have q : ∀ j, w i j * (ev e (X j) (Y j) - ev e (X i) (Y i)) = e 1 * (w i j * (X j - X i)) + e 2 * (w i j * (Y j - Y i)) := fun j => by unfold ev; ring
  rw [sum_congr rfl fun j _ => q j, sum_add_distrib, ← mul_sum, ← mul_sum, a, b]; ring

section

variable (K : W.Sphere F0 t) {w : I → I → ℝ} (hw : w ∈ Om W t)

include K hw

theorem corners : (px t w (t 0) = 0 ∧ py t w (t 0) = 0) ∧ (px t w (t 1) = 1 ∧ py t w (t 1) = 0) ∧ (px t w (t 2) = 0 ∧ py t w (t 2) = 1) := by
  have a := (sol_spec K hw.1 (unit3 1)).2; have b := (sol_spec K hw.1 (unit3 2)).2
  unfold px py; simp only [a, b]; simp [unit3]

theorem aff_ne {e : Fin 3 → ℝ} (he : e ≠ 0) : ∃ d, ev e (px t w (t d)) (py t w (t d)) ≠ 0 := by
  by_contra n; push Not at n
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := corners K hw
  have n0 := n 0; have n1 := n 1; have n2 := n 2
  rw [a1, a2] at n0; rw [b1, b2] at n1; rw [c1, c2] at n2
  unfold ev at n0 n1 n2
  refine he (funext fun x => ?_)
  fin_cases x
  · show e 0 = 0; linarith
  · show e 1 = 0; linarith
  · show e 2 = 0; linarith

theorem deg (b : I) : ∃ a c, W.Adj b a ∧ W.Adj b c ∧ a ≠ c := by
  obtain ⟨H, hH⟩ := K.cyc.some b
  obtain ⟨m, j, h1, _, h3, _, mj, _⟩ := ends K.cyc hH
  exact ⟨m, j, W.symm h1, h3, mj⟩

theorem tri_w (H : Φ) (i j k : I) (hi : W.At i H) (hj : W.At j H) (hk : W.At k H) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : D (px t w) (py t w) i j (px t w k) (py t w k) ≠ 0 := fun d => by
  obtain ⟨e, he, z1, z2, z3⟩ := exists_aff d
  have zi : Function.Injective (![i, j, k] : Fin 3 → I) := fun a b q => by fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨x, hx⟩ := noncollapse hw.1 K.con K.adj K.sph (deg K hw) (harm_ev (sol_spec K hw.1 _).1 (sol_spec K hw.1 _).1 e) (aff_ne K hw he) zi (H := H) (fun x => by fin_cases x; exacts [hi, hj, hk])
  fin_cases x
  exacts [hx z1, hx z2, hx z3]

theorem out_w (i j k : I) (a : W.Adj i j) (r : W.L j i = F0) : 0 ≤ D (px t w) (py t w) i j (px t w k) (py t w k) ∧ (¬ W.At k F0 → 0 < D (px t w) (py t w) i j (px t w k) (py t w k)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := corners K hw
  have h := harm_ev (sol_spec K hw.1 (unit3 1)).1 (sol_spec K hw.1 (unit3 2)).1 (Dc (px t w) (py t w) i j)
  have p : ∀ d, 0 ≤ ev (Dc (px t w) (py t w) i j) (px t w (t d)) (py t w (t d)) := fun d => by
    rw [ev_Dc]
    rcases K.only i j a r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases d <;> simp [D, a1, a2, b1, b2, c1, c2]
  have n : Dc (px t w) (py t w) i j ≠ 0 := fun q => by
    have q1 := congrFun q 1; have q2 := congrFun q 2
    rcases K.only i j a r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Dc, a1, a2, b1, b2, c1, c2] at q1 q2
  constructor
  · rw [← ev_Dc]; exact nonneg_of hw.1 K.con h p k
  · intro nk
    rw [← ev_Dc]
    exact pos_of hw.1 K.con h p (aff_ne K hw n) fun d q => nk ((K.att k).2 ⟨d, q⟩)

omit hw in
theorem base_pair {d e : Fin 3} (h : d ≠ e) : W.L (t d) (t e) = F0 ∨ W.L (t e) (t d) = F0 := by
  have : d = e + 1 ∨ e = d + 1 := by fin_cases d <;> fin_cases e <;> simp_all
  rcases this with rfl | rfl
  exacts [Or.inl (K.base e), Or.inr (K.base d)]

omit hw in
theorem off_base {i j : I} (a : W.Adj i j) : (W.L i j ≠ F0 ∧ W.L j i ≠ F0) ↔ ((∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra n; push Not at n
    obtain ⟨⟨d, rfl⟩, e, rfl⟩ := n
    rcases base_pair K (fun q : d = e => W.ne a (by rw [q])) with h | h
    exacts [h1 h, h2 h]
  · intro h
    constructor
    · intro q
      rcases K.only j i (W.symm a) q with ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ <;> rcases h with h | h
      exacts [h _ r', h _ r, h _ r', h _ r, h _ r', h _ r]
    · intro q
      rcases K.only i j a q with ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ <;> rcases h with h | h
      exacts [h _ r, h _ r', h _ r, h _ r', h _ r, h _ r']

theorem str_zero (i j : I) (n : ¬ W.Adj i j) : str t w i j = 0 := by
  by_cases h : (∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d
  · rw [str_off h, hw.1.zero i j n]
  · push Not at h
    obtain ⟨⟨d, rfl⟩, e, rfl⟩ := h
    have de : d = e := by by_contra q; exact n (K.adj d e q)
    subst de
    classical
    unfold str
    rw [hw.1.zero _ _ n, sum_eq_zero fun d' _ => sum_eq_zero fun e' _ => if_neg fun q => q.2.2 ((K.ti q.1).symm.trans (K.ti q.2.1)), sub_zero]

theorem exists_lw : ∃ l : Φ → Fin 3 → ℝ, l F0 = 0 ∧ ∀ i j, W.Adj i j → l (W.L j i) = l (W.L i j) + str t w i j • Dc (px t w) (py t w) i j :=
  exists_l K (str_symm K hw.1) (str_zero K hw) (balance K hw.1 1 (by decide)) (balance K hw.1 2 (by decide))

end

open Classical in
/-- The facet functions of the weight `w`. -/
noncomputable def lw (K : W.Sphere F0 t) (w : Om W t) : Φ → Fin 3 → ℝ := (exists_lw K w.2).choose

/-- A facet at each vertex. -/
noncomputable def fac (K : W.Sphere F0 t) (i : I) : Φ := (K.cyc.some i).choose

theorem fac_at (K : W.Sphere F0 t) (i : I) : W.At i (fac K i) := (K.cyc.some i).choose_spec

/-- The heights of the weight `w`. -/
noncomputable def hw' (K : W.Sphere F0 t) (w : Om W t) (i : I) : ℝ := ev (lw K w (fac K i)) (px t w.1 i) (py t w.1 i)

theorem ev_add (l : Fin 3 → ℝ) (c : ℝ) (e : Fin 3 → ℝ) (x y : ℝ) : ev (l + c • e) x y = ev l x y + c * ev e x y := by unfold ev; simp; ring

theorem inc_of (K : W.Sphere F0 t) {X Y : I → ℝ} {l : Φ → Fin 3 → ℝ} {s : I → I → ℝ} (h : ∀ i j, W.Adj i j → l (W.L j i) = l (W.L i j) + s i j • Dc X Y i j) {i : I} {H H' : Φ} (a : W.At i H) (a' : W.At i H') :
    ev (l H) (X i) (Y i) = ev (l H') (X i) (Y i) := by
  obtain ⟨m, j, h1, _, h3, _, mj, _⟩ := ends K.cyc a
  have fl : ∀ y, W.Adj i y → ev (l (W.L i y)) (X i) (Y i) = ev (l (W.L y i)) (X i) (Y i) := fun y hy => by rw [h i y hy, ev_add, ev_Dc, D_self.1]; ring
  rw [at_value K.sph (g := fun H => ev (l H) (X i) (Y i)) (W.symm h1) h3 mj fl a, at_value K.sph (g := fun H => ev (l H) (X i) (Y i)) (W.symm h1) h3 mj fl a']

/-- The weak inequalities. -/
def Weak (K : W.Sphere F0 t) (w : Om W t) : Prop :=
  (∀ i j k, W.Adj i j → W.L i j ≠ F0 → W.At k (W.L i j) → 0 ≤ D (px t w.1) (py t w.1) i j (px t w.1 k) (py t w.1 k)) ∧
  (∀ F k, F ≠ F0 → hw' K w k ≤ ev (lw K w F) (px t w.1 k) (py t w.1 k)) ∧ ∀ k, 0 ≤ hw' K w k

/-- The strict inequalities. -/
def Strict (K : W.Sphere F0 t) (w : Om W t) : Prop :=
  (∀ i j k, W.Adj i j → W.L i j ≠ F0 → W.At k (W.L i j) → k ≠ i → k ≠ j → 0 < D (px t w.1) (py t w.1) i j (px t w.1 k) (py t w.1 k)) ∧
  (∀ F k, F ≠ F0 → ¬ W.At k F → hw' K w k < ev (lw K w F) (px t w.1 k) (py t w.1 k)) ∧ ∀ k, ¬ W.At k F0 → 0 < hw' K w k

theorem mkFig (K : W.Sphere F0 t) (w : Om W t) (h : Weak K w) : Fig W F0 (px t w.1) (py t w.1) (hw' K w) (lw K w) (str t w.1) := by
  obtain ⟨l0, lj⟩ := (exists_lw K w.2).choose_spec
  refine ⟨fun i j a x y => ?_, fun i H a => inc_of K lj (fac_at K i) a, l0, fun i j a h1 h2 => ?_, fun i j k a r => (out_w K w.2 i j k a r).1, fun i j k a r => (out_w K w.2 i j k a r).2, tri_w K w.2, h.1, h.2.1, h.2.2⟩
  · rw [show lw K w (W.L j i) = _ from lj i j a, ev_add, ev_Dc]; unfold lw; ring
  · rw [str_off ((off_base K a).1 ⟨h1, h2⟩)]; exact w.2.1.pos i j a

theorem strict_of_weak [Finite Φ] (K : W.Sphere F0 t) (w : Om W t) (h : Weak K w) : Strict K w := by
  have G := mkFig K w h
  exact ⟨fun i j k a r hk k1 k2 => strict K.cyc G a r hk k1 k2, fun F k hF n => lt_of_le_of_ne (h.2.1 F k hF) fun q => n (contact K.cyc G hF q), fun k n => height_pos K.cyc G n⟩

theorem weak_of_strict (K : W.Sphere F0 t) (w : Om W t) (h : Strict K w) : Weak K w := by
  obtain ⟨l0, lj⟩ := (exists_lw K w.2).choose_spec
  refine ⟨fun i j k a r hk => ?_, fun F k hF => ?_, fun k => ?_⟩
  · by_cases k1 : k = i
    · rw [k1, D_self.1]
    by_cases k2 : k = j
    · rw [k2, D_self.2]
    exact (h.1 i j k a r hk k1 k2).le
  · by_cases n : W.At k F
    · exact (inc_of K lj (fac_at K k) n).le
    · exact (h.2.1 F k hF n).le
  · by_cases n : W.At k F0
    · have : hw' K w k = ev (lw K w F0) (px t w.1 k) (py t w.1 k) := inc_of K lj (fac_at K k) n
      rw [this, show lw K w F0 = 0 from l0]; simp [ev]
    · exact (h.2.2 k n).le

/-! ## Continuity -/

theorem px_cont (K : W.Sphere F0 t) (i : I) : Continuous fun w : Om W t => px t w.1 i := sol_cont K _ i
theorem py_cont (K : W.Sphere F0 t) (i : I) : Continuous fun w : Om W t => py t w.1 i := sol_cont K _ i

theorem w_cont (i j : I) : Continuous fun w : Om W t => w.1 i j := (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem str_cont (K : W.Sphere F0 t) (i j : I) : Continuous fun w : Om W t => str t w.1 i j := by
  classical
  unfold str
  refine (w_cont i j).sub (continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun e _ => ?_)
  split_ifs
  · unfold flux lap
    exact continuous_finsetSum _ fun k _ => (w_cont _ k).mul ((sol_cont K _ k).sub (sol_cont K _ _))
  · exact continuous_const

theorem Dc_cont (K : W.Sphere F0 t) (i j : I) (c : Fin 3) : Continuous fun w : Om W t => Dc (px t w.1) (py t w.1) i j c := by
  have a := px_cont K i; have b := px_cont K j; have a' := py_cont K i; have b' := py_cont K j
  fin_cases c
  · show Continuous fun w : Om W t => -(px t w.1 j - px t w.1 i) * py t w.1 i + (py t w.1 j - py t w.1 i) * px t w.1 i
    fun_prop
  · show Continuous fun w : Om W t => -(py t w.1 j - py t w.1 i); fun_prop
  · show Continuous fun w : Om W t => px t w.1 j - px t w.1 i; fun_prop

theorem lw_cont (K : W.Sphere F0 t) (F : Φ) : ∀ c, Continuous fun w : Om W t => lw K w F c := by
  induction K.cyc.dual F with
  | refl =>
    intro c
    have : (fun w : Om W t => lw K w F0 c) = fun _ => 0 := funext fun w => by rw [show lw K w F0 = 0 from (exists_lw K w.2).choose_spec.1]; rfl
    rw [this]; exact continuous_const
  | tail _ st ih =>
    intro c
    obtain ⟨i, j, a, e1, e2⟩ := st
    have : (fun w : Om W t => lw K w (W.L j i) c) = fun w => lw K w (W.L i j) c + str t w.1 i j * Dc (px t w.1) (py t w.1) i j c := funext fun w => by
      rw [show lw K w (W.L j i) = _ from (exists_lw K w.2).choose_spec.2 i j a]; rfl
    rw [← e2, this, e1]
    exact (ih c).add ((str_cont K i j).mul (Dc_cont K i j c))

theorem ev_cont {T : Type} [TopologicalSpace T] {l : T → Fin 3 → ℝ} {x y : T → ℝ} (h : ∀ c, Continuous fun w => l w c) (hx : Continuous x) (hy : Continuous y) : Continuous fun w => ev (l w) (x w) (y w) := by
  unfold ev; exact ((h 0).add ((h 1).mul hx)).add ((h 2).mul hy)

theorem hw_cont (K : W.Sphere F0 t) (i : I) : Continuous fun w : Om W t => hw' K w i := ev_cont (lw_cont K _) (px_cont K i) (py_cont K i)

theorem D_cont (K : W.Sphere F0 t) (i j k : I) : Continuous fun w : Om W t => D (px t w.1) (py t w.1) i j (px t w.1 k) (py t w.1 k) := by
  simp only [← ev_Dc]; exact ev_cont (Dc_cont K i j) (px_cont K k) (py_cont K k)

/-- **Each weight has a lifted drawing**, if one weight has. -/
theorem all_weak [Finite Φ] (K : W.Sphere F0 t) (ne : ∃ w, Weak K w) (w : Om W t) : Weak K w := by
  have cl : IsClosed {w | Weak K w} := by
    unfold Weak
    simp only [Set.setOf_and, Set.setOf_forall]
    refine ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (D_cont K i j k)).inter
      ((isClosed_iInter fun F => isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le (hw_cont K k) (ev_cont (lw_cont K F) (px_cont K k) (py_cont K k))).inter (isClosed_iInter fun k => isClosed_le continuous_const (hw_cont K k))))
  have op : IsOpen {w | Weak K w} := by
    have e : {w | Weak K w} = {w | Strict K w} := Set.ext fun w => ⟨strict_of_weak K w, weak_of_strict K w⟩
    rw [e]; unfold Strict
    simp only [Set.setOf_and, Set.setOf_forall]
    refine ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (D_cont K i j k)).inter
      ((isOpen_iInter_of_finite fun F => isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt (hw_cont K k) (ev_cont (lw_cont K F) (px_cont K k) (py_cont K k))).inter (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hw_cont K k))))
  have pc : PreconnectedSpace (Om W t) := Subtype.preconnectedSpace (om_convex W t).isPreconnected
  have := IsClopen.eq_univ ⟨cl, op⟩ ne
  show w ∈ {w | Weak K w}
  rw [this]; trivial

end LiftLemma
