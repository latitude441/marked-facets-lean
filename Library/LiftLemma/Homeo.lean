/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LiftLemma.Space

/-!
# The homeomorphism

Hand proof: see `Library/LiftLemma/Space.lean`. `Rl` is the space of the lifted drawings with the three base points fixed. `weights_homeo`: it is homeomorphic to the space `Om` of the weights. `lifted_homeo`: it is homeomorphic to `ℝ^r`, with one coordinate for each edge that is not
on the base triangle (the logarithm of the weight).
-/

@[expose] public section

open Relation Finset Matrix

namespace LiftLemma

variable {I Φ : Type} [Fintype I] {W : Web I Φ} {F0 : Φ} {t : Fin 3 → I}

/-- The lifted drawings with fixed base points. -/
def Rl (W : Web I Φ) (F0 : Φ) (t : Fin 3 → I) : Set (I → Fin 3 → ℝ) :=
  {p | (p (t 0) = ![0, 0, 0] ∧ p (t 1) = ![1, 0, 0] ∧ p (t 2) = ![0, 1, 0]) ∧ ∃ l s, Fig W F0 (fun i => p i 0) (fun i => p i 1) (fun i => p i 2) l s}

theorem fig_unique (K : W.Sphere F0 t) {X Y h : I → ℝ} {l l' : Φ → Fin 3 → ℝ} {s s' : I → I → ℝ} (G : Fig W F0 X Y h l s) (G' : Fig W F0 X Y h l' s') : l = l' ∧ ∀ i j, W.Adj i j → s i j = s' i j := by
  have e : l = l' := by
    funext F
    obtain ⟨v, hv⟩ := nonempty_facet K.cyc G F
    obtain ⟨m, j, h1, _, h3, _, mj, hm, hj⟩ := ends K.cyc hv
    refine sub_eq_zero.1 (ev_zero (G.tri F v j m hv hj hm (W.ne h3) (W.ne h1).symm mj.symm) ?_ ?_ ?_) <;> rw [ev_sub, ← G.inc _ F (by assumption), ← G'.inc _ F (by assumption), sub_self]
  refine ⟨e, fun i j a => ?_⟩
  subst e
  obtain ⟨k, hk, k1, k2⟩ := third K.cyc G a
  have j1 := G.jump i j a (X k) (Y k)
  rw [G'.jump i j a (X k) (Y k)] at j1
  exact (mul_right_cancel₀ (G.tri _ i j k ⟨j, a, rfl⟩ (K.cyc.next a) hk (W.ne a) k1.symm k2.symm) j1).symm

section

variable (K : W.Sphere F0 t) {X Y h : I → ℝ} {l : Φ → Fin 3 → ℝ} {s : I → I → ℝ} (G : Fig W F0 X Y h l s)

include K G

theorem s_symm {i j : I} (a : W.Adj i j) : s i j = s j i := by
  obtain ⟨k, hk, k1, k2⟩ := third K.cyc G a
  have j1 := G.jump i j a (X k) (Y k)
  have j2 := G.jump j i (W.symm a) (X k) (Y k)
  rw [D_swap] at j2
  exact mul_right_cancel₀ (G.tri _ i j k ⟨j, a, rfl⟩ (K.cyc.next a) hk (W.ne a) k1.symm k2.symm) (by linarith)

open Classical in
theorem fig_balance (i : I) : ∑ j, (if W.Adj i j then s i j else 0) * (X j - X i) = 0 ∧ ∑ j, (if W.Adj i j then s i j else 0) * (Y j - Y i) = 0 := by
  have key : ∀ x y, ∑ j, (if W.Adj i j then s i j else 0) * D X Y i j x y = 0 := fun x y => by
    have := K.cancel (fun F => ev (l F) x y) i
    have e : ∀ j, (if W.Adj i j then s i j else 0) * D X Y i j x y = -(if W.Adj i j then ev (l (W.L i j)) x y - ev (l (W.L j i)) x y else 0) := fun j => by
      by_cases a : W.Adj i j
      · rw [if_pos a, if_pos a, ← G.jump i j a]; ring
      · rw [if_neg a, if_neg a]; ring
    rw [sum_congr rfl fun j _ => e j, sum_neg_distrib, this, neg_zero]
  constructor
  · refine (sum_congr rfl fun j _ => ?_).trans (key (X i) (Y i + 1))
    unfold D; ring
  · have k := key (X i + 1) (Y i)
    rw [← neg_eq_zero, ← sum_neg_distrib]
    refine (sum_congr rfl fun j _ => ?_).trans k
    unfold D; ring

end

open Classical in
/-- The weights of a drawing with stress `s`. -/
noncomputable def wt (W : Web I Φ) (t : Fin 3 → I) (s : I → I → ℝ) (i j : I) : ℝ := if W.Adj i j then (if (∃ d, i = t d) ∧ ∃ e, j = t e then 1 else s i j) else 0

section

variable (K : W.Sphere F0 t) {X Y h : I → ℝ} {l : Φ → Fin 3 → ℝ} {s : I → I → ℝ} (G : Fig W F0 X Y h l s)

omit [Fintype I] in
theorem wt_off {i j : I} (h : (∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d) (a : W.Adj i j) : wt W t s i j = s i j := by
  classical
  unfold wt
  rw [if_pos a, if_neg]
  rintro ⟨⟨d, r⟩, e, r'⟩
  rcases h with h | h
  exacts [h d r, h e r']

include K G

theorem wt_mem : wt W t s ∈ Om W t := by
  classical
  refine ⟨⟨fun i j => ?_, fun i j a => ?_, fun i j n => by unfold wt; rw [if_neg n]⟩, fun d e h => ?_⟩
  · unfold wt
    by_cases a : W.Adj i j
    · rw [if_pos a, if_pos (W.symm a), s_symm K G a]
      exact if_congr and_comm rfl rfl
    · rw [if_neg a, if_neg fun q => a (W.symm q)]
  · by_cases h : (∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d
    · rw [wt_off h a]
      obtain ⟨h1, h2⟩ := (off_base K a).2 h
      exact G.spos i j a h1 h2
    · push Not at h
      unfold wt; rw [if_pos a, if_pos h]; exact one_pos
  · unfold wt; rw [if_pos (K.adj d e h), if_pos ⟨⟨d, rfl⟩, e, rfl⟩]

variable (cx : X (t 0) = 0 ∧ X (t 1) = 1 ∧ X (t 2) = 0) (cy : Y (t 0) = 0 ∧ Y (t 1) = 0 ∧ Y (t 2) = 1)

include cx cy

theorem px_wt : px t (wt W t s) = X ∧ py t (wt W t s) = Y := by
  classical
  have hm := (wt_mem K G).1
  have e : ∀ i, (∀ d, i ≠ t d) → ∀ j, wt W t s i j = if W.Adj i j then s i j else 0 := fun i hi j => by
    by_cases a : W.Adj i j
    · rw [wt_off (Or.inl hi) a, if_pos a]
    · unfold wt; rw [if_neg a, if_neg a]
  constructor
  · refine harm_unique K hm (sol_spec K hm _).1 (fun i hi => ?_) fun d => ?_
    · simp only [e i hi]; exact (fig_balance K G i).1
    · rw [show px t (wt W t s) (t d) = _ from (sol_spec K hm _).2 d]; fin_cases d <;> simp [unit3, cx]
  · refine harm_unique K hm (sol_spec K hm _).1 (fun i hi => ?_) fun d => ?_
    · simp only [e i hi]; exact (fig_balance K G i).2
    · rw [show py t (wt W t s) (t d) = _ from (sol_spec K hm _).2 d]; fin_cases d <;> simp [unit3, cy]

theorem str_wt {i j : I} (a : W.Adj i j) : str t (wt W t s) i j = s i j := by
  classical
  by_cases h : (∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d
  · rw [str_off h, wt_off h a]
  push Not at h
  obtain ⟨⟨d, rfl⟩, e, rfl⟩ := h
  have hm := wt_mem K G
  obtain ⟨ex, ey⟩ := px_wt K G cx cy
  have b1 := balance K hm.1 1 (by decide) (t d)
  have b2 := balance K hm.1 2 (by decide) (t d)
  change ∑ j, str t (wt W t s) (t d) j * (px t (wt W t s) j - px t (wt W t s) (t d)) = 0 at b1
  change ∑ j, str t (wt W t s) (t d) j * (py t (wt W t s) j - py t (wt W t s) (t d)) = 0 at b2
  rw [ex] at b1; rw [ey] at b2
  obtain ⟨c1, c2⟩ := fig_balance K G (t d)
  set δ : I → ℝ := fun j => str t (wt W t s) (t d) j - if W.Adj (t d) j then s (t d) j else 0 with hδ
  have δ0 : ∀ j, j ∉ Set.range t → δ j = 0 := fun j hj => by
    have hj : ∀ e, j ≠ t e := fun e q => hj ⟨e, q.symm⟩
    simp only [hδ]
    rw [str_off (Or.inr hj)]
    by_cases a : W.Adj (t d) j
    · rw [wt_off (Or.inr hj) a, if_pos a, sub_self]
    · rw [if_neg a]; unfold wt; rw [if_neg a, sub_self]
  have tr : ∀ φ : I → ℝ, ∑ e, δ (t e) * φ (t e) = ∑ j, δ j * φ j := fun φ =>
    Fintype.sum_of_injective t K.ti _ _ (fun j hj => by rw [δ0 j hj, zero_mul]) fun e => rfl
  have d1 : ∑ e, δ (t e) * (X (t e) - X (t d)) = 0 := by
    rw [tr fun j => X j - X (t d)]; simp only [hδ, sub_mul, sum_sub_distrib]; rw [b1, c1, sub_zero]
  have d2 : ∑ e, δ (t e) * (Y (t e) - Y (t d)) = 0 := by
    rw [tr fun j => Y j - Y (t d)]; simp only [hδ, sub_mul, sum_sub_distrib]; rw [b2, c2, sub_zero]
  have de : d ≠ e := fun q => W.ne a (by rw [q])
  have : δ (t e) = 0 := by
    rw [Fin.sum_univ_three] at d1 d2
    obtain ⟨x0, x1, x2⟩ := cx
    obtain ⟨y0, y1, y2⟩ := cy
    rw [x0, x1, x2] at d1; rw [y0, y1, y2] at d2
    fin_cases d <;> fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, x0, x1, x2, y0, y1, y2, ne_eq, not_true_eq_false] at d1 d2 de ⊢ <;> linarith
  simp only [hδ] at this
  rw [if_pos a] at this; linarith

theorem lw_wt : lw K ⟨_, wt_mem K G⟩ = l := by
  obtain ⟨l0, lj⟩ := (exists_lw K (wt_mem K G)).choose_spec
  obtain ⟨ex, ey⟩ := px_wt K G cx cy
  refine l_unique K (l0.trans G.base.symm) fun i j a => ?_
  have e1 : lw K ⟨_, wt_mem K G⟩ (W.L j i) - lw K ⟨_, wt_mem K G⟩ (W.L i j) = s i j • Dc X Y i j := by
    have q : lw K ⟨_, wt_mem K G⟩ (W.L j i) = lw K ⟨_, wt_mem K G⟩ (W.L i j) + str t (wt W t s) i j • Dc (px t (wt W t s)) (py t (wt W t s)) i j := lj i j a
    rw [q, str_wt K G cx cy a, add_sub_cancel_left, ex, ey]
  rw [e1]
  have g := G.jump i j a
  have q0 := g 0 0; have q1 := g 1 0; have q2 := g 0 1
  simp only [← ev_Dc] at q0 q1 q2
  unfold ev at q0 q1 q2
  funext c
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  fin_cases c
  · show s i j * Dc X Y i j 0 = l (W.L j i) 0 - l (W.L i j) 0; linarith
  · show s i j * Dc X Y i j 1 = l (W.L j i) 1 - l (W.L i j) 1; linarith
  · show s i j * Dc X Y i j 2 = l (W.L j i) 2 - l (W.L i j) 2; linarith

theorem hw_wt : hw' K ⟨_, wt_mem K G⟩ = h := by
  funext i
  obtain ⟨ex, ey⟩ := px_wt K G cx cy
  unfold hw'
  rw [lw_wt K G cx cy]
  simp only [ex, ey]
  exact (G.inc i _ (fac_at K i)).symm

theorem weak_wt : Weak K ⟨_, wt_mem K G⟩ := by
  obtain ⟨ex, ey⟩ := px_wt K G cx cy
  unfold Weak
  rw [hw_wt K G cx cy, lw_wt K G cx cy]
  simp only [ex, ey]
  exact ⟨G.ori, G.up, G.low⟩

end

/-! ## The two maps -/

theorem rl_corners {p : I → Fin 3 → ℝ} (h : p ∈ Rl W F0 t) : (p (t 0) 0 = 0 ∧ p (t 1) 0 = 1 ∧ p (t 2) 0 = 0) ∧ (p (t 0) 1 = 0 ∧ p (t 1) 1 = 0 ∧ p (t 2) 1 = 1) := by
  obtain ⟨⟨a, b, c⟩, _⟩ := h
  rw [a, b, c]; simp

/-- The facet functions of a drawing. -/
noncomputable def lp (p : Rl W F0 t) : Φ → Fin 3 → ℝ := p.2.2.choose
/-- The stress of a drawing. -/
noncomputable def sp (p : Rl W F0 t) : I → I → ℝ := p.2.2.choose_spec.choose

theorem figp (p : Rl W F0 t) : Fig W F0 (fun i => p.1 i 0) (fun i => p.1 i 1) (fun i => p.1 i 2) (lp p) (sp p) := p.2.2.choose_spec.choose_spec

/-- From drawings to weights. -/
noncomputable def toW (K : W.Sphere F0 t) (p : Rl W F0 t) : Om W t := ⟨_, wt_mem K (figp p)⟩

/-- From weights to drawings. -/
noncomputable def toP (K : W.Sphere F0 t) (al : ∀ w, Weak K w) (w : Om W t) : Rl W F0 t := by
  refine ⟨fun i => ![px t w.1 i, py t w.1 i, hw' K w i], ?_, lw K w, str t w.1, mkFig K w (al w)⟩
  have G := mkFig K w (al w)
  have z : ∀ d, hw' K w (t d) = 0 := fun d => by rw [G.inc _ F0 ((K.att _).2 ⟨d, rfl⟩), G.base]; simp [ev]
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := corners K w.2
  dsimp only
  rw [z, z, z, a1, a2, b1, b2, c1, c2]; exact ⟨rfl, rfl, rfl⟩

theorem toP_toW (K : W.Sphere F0 t) (al : ∀ w, Weak K w) (p : Rl W F0 t) : toP K al (toW K p) = p := by
  obtain ⟨cx, cy⟩ := rl_corners p.2
  obtain ⟨ex, ey⟩ := px_wt K (figp p) cx cy
  refine Subtype.ext (funext fun i => funext fun c => ?_)
  fin_cases c
  · exact congrFun ex i
  · exact congrFun ey i
  · exact congrFun (hw_wt K (figp p) cx cy) i

theorem toW_toP (K : W.Sphere F0 t) (al : ∀ w, Weak K w) (w : Om W t) : toW K (toP K al w) = w := by
  classical
  have u := (fig_unique K (figp (toP K al w)) (mkFig K w (al w))).2
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  show wt W t (sp (toP K al w)) i j = w.1 i j
  by_cases a : W.Adj i j
  · by_cases h : (∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d
    · rw [wt_off h a, u i j a, str_off h]
    · push Not at h
      unfold wt; rw [if_pos a, if_pos h]
      obtain ⟨⟨d, rfl⟩, e, rfl⟩ := h
      exact (w.2.2 d e fun q => W.ne a (by rw [q])).symm
  · unfold wt; rw [if_neg a, w.2.1.zero i j a]

theorem toP_cont (K : W.Sphere F0 t) (al : ∀ w, Weak K w) : Continuous (toP K al) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun c => ?_) _
  fin_cases c
  · exact px_cont K i
  · exact py_cont K i
  · exact hw_cont K i

theorem p_cont (i : I) (c : Fin 3) : Continuous fun p : Rl W F0 t => p.1 i c := (continuous_apply c).comp ((continuous_apply i).comp continuous_subtype_val)

theorem Dp_cont (i j k : I) : Continuous fun p : Rl W F0 t => D (fun i => p.1 i 0) (fun i => p.1 i 1) i j (p.1 k 0) (p.1 k 1) := by
  have a := p_cont (W := W) (F0 := F0) (t := t)
  unfold D
  exact (((a j 0).sub (a i 0)).mul ((a k 1).sub (a i 1))).sub (((a j 1).sub (a i 1)).mul ((a k 0).sub (a i 0)))

theorem lp_cont (K : W.Sphere F0 t) (F : Φ) : ∀ c, Continuous fun p : Rl W F0 t => lp p F c := by
  have a := p_cont (W := W) (F0 := F0) (t := t)
  obtain ⟨v, hv⟩ : ∃ v, W.At v F := by
    by_cases e : F = F0
    · exact e ▸ K.cyc.base0
    · obtain ⟨v, hv, _⟩ := K.cyc.other F e; exact ⟨v, hv⟩
  obtain ⟨m, j, h1, _, h3, _, mj, hm, hj⟩ := ends K.cyc hv
  have dn : ∀ p : Rl W F0 t, D (fun i => p.1 i 0) (fun i => p.1 i 1) v j (p.1 m 0) (p.1 m 1) ≠ 0 := fun p => (figp p).tri F v j m hv hj hm (W.ne h3) (W.ne h1).symm mj.symm
  have i1 : ∀ p : Rl W F0 t, p.1 v 2 = _ := fun p => (figp p).inc v F hv
  have i2 : ∀ p : Rl W F0 t, p.1 j 2 = _ := fun p => (figp p).inc j F hj
  have i3 : ∀ p : Rl W F0 t, p.1 m 2 = _ := fun p => (figp p).inc m F hm
  have e1 : (fun p : Rl W F0 t => lp p F 1) = fun p => ((p.1 j 2 - p.1 v 2) * (p.1 m 1 - p.1 v 1) - (p.1 m 2 - p.1 v 2) * (p.1 j 1 - p.1 v 1)) / D (fun i => p.1 i 0) (fun i => p.1 i 1) v j (p.1 m 0) (p.1 m 1) := funext fun p => by
    rw [eq_div_iff (dn p), i1 p, i2 p, i3 p]; unfold ev D; ring
  have e2 : (fun p : Rl W F0 t => lp p F 2) = fun p => ((p.1 m 2 - p.1 v 2) * (p.1 j 0 - p.1 v 0) - (p.1 j 2 - p.1 v 2) * (p.1 m 0 - p.1 v 0)) / D (fun i => p.1 i 0) (fun i => p.1 i 1) v j (p.1 m 0) (p.1 m 1) := funext fun p => by
    rw [eq_div_iff (dn p), i1 p, i2 p, i3 p]; unfold ev D; ring
  have c1 : Continuous fun p : Rl W F0 t => lp p F 1 := by
    rw [e1]; exact ((((a j 2).sub (a v 2)).mul ((a m 1).sub (a v 1))).sub (((a m 2).sub (a v 2)).mul ((a j 1).sub (a v 1)))).div (Dp_cont v j m) dn
  have c2 : Continuous fun p : Rl W F0 t => lp p F 2 := by
    rw [e2]; exact ((((a m 2).sub (a v 2)).mul ((a j 0).sub (a v 0))).sub (((a j 2).sub (a v 2)).mul ((a m 0).sub (a v 0)))).div (Dp_cont v j m) dn
  have e0 : (fun p : Rl W F0 t => lp p F 0) = fun p => p.1 v 2 - lp p F 1 * p.1 v 0 - lp p F 2 * p.1 v 1 := funext fun p => by rw [i1 p]; unfold ev; ring
  intro c
  fin_cases c
  · show Continuous fun p : Rl W F0 t => lp p F 0
    rw [e0]; exact ((a v 2).sub (c1.mul (a v 0))).sub (c2.mul (a v 1))
  · exact c1
  · exact c2

theorem sp_cont (K : W.Sphere F0 t) {i j : I} (a : W.Adj i j) : Continuous fun p : Rl W F0 t => sp p i j := by
  obtain ⟨m, h1, h2⟩ := K.cyc.prev (⟨j, a, rfl⟩ : W.At i (W.L i j))
  have mj : m ≠ j := fun e => K.cyc.split a (by rw [← h2, e])
  have dn : ∀ p : Rl W F0 t, D (fun i => p.1 i 0) (fun i => p.1 i 1) i j (p.1 m 0) (p.1 m 1) ≠ 0 := fun p =>
    (figp p).tri _ i j m ⟨j, a, rfl⟩ (K.cyc.next a) ⟨i, h1, h2⟩ (W.ne a) (W.ne h1).symm mj.symm
  have e : (fun p : Rl W F0 t => sp p i j) = fun p => (ev (lp p (W.L j i)) (p.1 m 0) (p.1 m 1) - ev (lp p (W.L i j)) (p.1 m 0) (p.1 m 1)) / D (fun i => p.1 i 0) (fun i => p.1 i 1) i j (p.1 m 0) (p.1 m 1) := funext fun p => by
    rw [eq_div_iff (dn p)]; exact ((figp p).jump i j a _ _).symm
  rw [e]
  exact ((ev_cont (lp_cont K _) (p_cont m 0) (p_cont m 1)).sub (ev_cont (lp_cont K _) (p_cont m 0) (p_cont m 1))).div (Dp_cont i j m) dn

theorem toW_cont (K : W.Sphere F0 t) : Continuous (toW K) := by
  classical
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  unfold wt
  split_ifs with a b
  · exact continuous_const
  · exact sp_cont K a
  · exact continuous_const

/-- **The lift lemma for a spherical web, weights form.** -/
noncomputable def weights_homeo [Finite Φ] (K : W.Sphere F0 t) (ne : (Rl W F0 t).Nonempty) : Rl W F0 t ≃ₜ Om W t :=
  have al : ∀ w, Weak K w := all_weak K (by
    obtain ⟨p, hp⟩ := ne
    obtain ⟨cx, cy⟩ := rl_corners hp
    exact ⟨_, weak_wt K (figp ⟨p, hp⟩) cx cy⟩)
  { toFun := toW K
    invFun := toP K al
    left_inv := toP_toW K al
    right_inv := toW_toP K al
    continuous_toFun := toW_cont K
    continuous_invFun := toP_cont K al }

/-! ## Coordinates -/

/-- The edges that are not on the base triangle. -/
def E0 (W : Web I Φ) (t : Fin 3 → I) : Set (Sym2 I) := {z | ∃ i j, z = s(i, j) ∧ W.Adj i j ∧ ((∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d)}

omit [Fintype I] in
theorem e0_iff {i j : I} : s(i, j) ∈ E0 W t ↔ W.Adj i j ∧ ((∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d) := by
  constructor
  · rintro ⟨i', j', e, a, h⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨a, h⟩, ⟨W.symm a, h.symm⟩]
  · rintro ⟨a, h⟩; exact ⟨i, j, rfl, a, h⟩

open Classical in
/-- The weights are the positive functions on the edges off the base. -/
noncomputable def om_homeo (K : W.Sphere F0 t) : Om W t ≃ₜ (E0 W t → Set.Ioi (0 : ℝ)) where
  toFun w e := ⟨Sym2.lift ⟨w.1, w.2.1.symm⟩ e.1, by
    obtain ⟨z, i, j, rfl, a, _⟩ := e
    exact w.2.1.pos i j a⟩
  invFun f := ⟨fun i j => if h : s(i, j) ∈ E0 W t then (f ⟨_, h⟩).1 else if W.Adj i j then 1 else 0, by
    refine ⟨⟨fun i j => ?_, fun i j a => ?_, fun i j n => ?_⟩, fun d e h => ?_⟩
    · simp only [Sym2.eq_swap (a := i) (b := j), show W.Adj i j ↔ W.Adj j i from ⟨W.symm, W.symm⟩]
    · split_ifs with h
      exacts [(f ⟨_, h⟩).2, one_pos]
    · rw [dif_neg fun q => n (e0_iff.1 q).1, if_neg n]
    · beta_reduce
      rw [dif_neg, if_pos (K.adj d e h)]
      intro q
      rcases (e0_iff.1 q).2 with r | r
      exacts [r d rfl, r e rfl]⟩
  left_inv w := by
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    dsimp only
    split_ifs with h a
    · rfl
    · have : ¬((∀ d, i ≠ t d) ∨ ∀ d, j ≠ t d) := fun q => h (e0_iff.2 ⟨a, q⟩)
      push Not at this
      obtain ⟨⟨d, rfl⟩, e, rfl⟩ := this
      exact (w.2.2 d e fun q => W.ne a (by rw [q])).symm
    · exact (w.2.1.zero i j a).symm
  right_inv f := by
    funext ⟨z, hz⟩
    obtain ⟨i, j, rfl, a, h⟩ := hz
    refine Subtype.ext ?_
    show (if h : s(i, j) ∈ E0 W t then (f ⟨_, h⟩).1 else if W.Adj i j then 1 else 0) = _
    rw [dif_pos (e0_iff.2 ⟨a, h⟩)]
  continuous_toFun := by
    refine continuous_pi fun ⟨z, hz⟩ => Continuous.subtype_mk ?_ _
    obtain ⟨i, j, rfl, a, h⟩ := hz
    exact w_cont i j
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    split_ifs with h a
    · exact continuous_subtype_val.comp (continuous_apply _)
    · exact continuous_const
    · exact continuous_const

/-- **The lift lemma for a spherical web.** The space of the lifted drawings is `ℝ^r`, where `r` is the number of the edges off the base triangle. -/
theorem lifted_homeo [Finite Φ] (K : W.Sphere F0 t) (ne : (Rl W F0 t).Nonempty) : Nonempty (Rl W F0 t ≃ₜ (Fin (E0 W t).ncard → ℝ)) := by
  have e : E0 W t ≃ Fin (E0 W t).ncard := by
    have := Nat.card_coe_set_eq (E0 W t)
    exact this ▸ Finite.equivFin (E0 W t)
  exact ⟨(weights_homeo K ne).trans ((om_homeo K).trans ((Homeomorph.piCongrRight fun _ => Real.expOrderIso.toHomeomorph.symm).trans (Homeomorph.piCongrLeft (Y := fun _ => ℝ) e)))⟩

end LiftLemma
