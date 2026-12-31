/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Polynomial.CauchyBound
public import Library.TwoPolygonsJointAll.Definable

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== SOURCE
A tool for `BoundedDeformation.lean`, which proves what Step 8.d of the paper needs of a cited theorem. The paper does not print it.

=== HAND PROOF
`argmin_cont`. Let l ≤ u and F be continuous, and let g(x) be the only point of [l(x), u(x)] where |F(x, ·)| is least. Let x → x₀ along an ultrafilter. The g(x) are in a compact interval, so they have a limit y. Then l(x₀) ≤ y ≤ u(x₀). For z in [l(x₀), u(x₀)] the points max(l(x), min(u(x), z)) are in [l(x), u(x)] and tend to z, so |F(x₀, y)| ≤ |F(x₀, z)|. So y = g(x₀).
`nodes`. Induction on the degree d of the monic polynomials Q_x; the case d = 0 has no zeros. Let d + 1 be the degree. The derivative, divided by d + 1, is a monic family of degree d. Let c_0 ≤ c_1 ≤ … ≤ c_(d-1) be its functions. Let M be 1 plus the sum of all |coefficients| of Q_x and all |c_i(x)|; it is a bound for the zeros of Q_x (the bound of Cauchy) and for the c_i. On each of the d + 1 intervals between the neighbours in -M, c_0, …, c_(d-1), M the derivative has no zero inside, so Q_x is injective there by the theorem of Rolle.
So |Q_x| has only one least point on the interval: if a < b were two, then Q_x(a) = -Q_x(b) ≠ 0, and between them Q_x has a zero, where |Q_x| is smaller. Let g_i(x) be this point. It is continuous in x by `argmin_cont`, it is defined by a first-order formula, and g_0 ≤ c_0 ≤ g_1 ≤ c_1 ≤ …. A zero of Q_x lies in (-M, M), so in one of the intervals, and there it is the least point of |Q_x|.

=== FIDELITY
`Fam Q d`: Q_x, x ∈ ℝ^k, are monic real polynomials of degree d whose coefficients are continuous functions of x with graphs that are semialgebraic over the real algebraic numbers (`DF`). `nodes`: there are functions g_i, i = 0, 1, …, on ℝ^k, continuous and semialgebraic, with g_i ≤ g_(i+1), such that each real zero of Q_x is g_i(x) for some i < d. It does not say that every g_i(x) is a zero. No cited theorem and no hypothesis.
-/

/-! # Marked facet steps: root functions -/

open Filter Topology Polynomial

set_option linter.unusedSectionVars false

namespace PL.M5.Bd

open PT4.Jc

variable {k j : Type}

theorem df_pow {f : (k → ℝ) → ℝ} (h : DF f) : ∀ i : ℕ, DF fun y => f y ^ i
  | 0 => by simpa using DF.rat (k := k) 1
  | i + 1 => by simp only [pow_succ]; exact (df_pow h i).mul h

/-- a family of monic polynomials of degree d in one variable, with continuous definable coefficients -/
structure Fam (Q : (k → ℝ) → ℝ[X]) (d : ℕ) : Prop where
  mon : ∀ x, (Q x).Monic
  deg : ∀ x, (Q x).natDegree = d
  cont : ∀ i, Continuous fun x => (Q x).coeff i
  df : ∀ i, DF fun x => (Q x).coeff i

theorem Fam.ev {Q : (k → ℝ) → ℝ[X]} {d : ℕ} (h : Fam Q d) (x : k → ℝ) (y : ℝ) : (Q x).eval y = ∑ i ∈ Finset.range (d + 1), (Q x).coeff i * y ^ i := by
  rw [eval_eq_sum_range, h.deg]

theorem Fam.evc {Q : (k → ℝ) → ℝ[X]} {d : ℕ} (h : Fam Q d) : Continuous fun z : (k → ℝ) × ℝ => (Q z.1).eval z.2 := by
  simp only [h.ev]
  exact continuous_finsetSum _ fun i _ => ((h.cont i).comp continuous_fst).mul (continuous_snd.pow i)

theorem Fam.evd [Finite k] {Q : (k → ℝ) → ℝ[X]} {d : ℕ} (h : Fam Q d) {u : k → (j → ℝ) → ℝ} {y : (j → ℝ) → ℝ} (hu : ∀ i, DF (u i)) (hy : DF y) : DF fun z => (Q fun i => u i z).eval (y z) := by
  simp only [h.ev]
  exact DF.sum _ fun i => (DF.comp (h.df i) hu).mul (df_pow hy i)

/-- the derivative, with leading coefficient 1 -/
theorem Fam.der {Q : (k → ℝ) → ℝ[X]} {d : ℕ} (h : Fam Q (d + 1)) : Fam (fun x => C ((d + 1 : ℝ)⁻¹) * derivative (Q x)) d := by
  have c : ∀ x i, (C ((d + 1 : ℝ)⁻¹) * derivative (Q x)).coeff i = (d + 1 : ℝ)⁻¹ * ((Q x).coeff (i + 1) * (i + 1)) := fun x i => by rw [coeff_C_mul, coeff_derivative]
  have t : ∀ x, (C ((d + 1 : ℝ)⁻¹) * derivative (Q x)).coeff d = 1 := fun x => by
    have : (Q x).coeff (d + 1) = 1 := by have := h.mon x; rwa [Monic, leadingCoeff, h.deg] at this
    rw [c, this, one_mul]; exact inv_mul_cancel₀ (by positivity)
  have n : ∀ x, (C ((d + 1 : ℝ)⁻¹) * derivative (Q x)).natDegree ≤ d := fun x => by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans ?_)
    rw [h.deg]; rfl
  refine ⟨fun x => monic_of_natDegree_le_of_coeff_eq_one d (n x) (t x), fun x => natDegree_eq_of_le_of_coeff_ne_zero (n x) (by rw [t]; exact one_ne_zero), fun i => ?_, fun i => ?_⟩
  · simp only [c]; exact continuous_const.mul ((h.cont _).mul continuous_const)
  · simp only [c]
    have a := (DF.rat (k := k) ((d + 1 : ℚ)⁻¹)).mul ((h.df (i + 1)).mul (DF.rat ((i : ℚ) + 1)))
    push_cast at a; exact a

/-- the unique point of an interval where |F| is least depends continuously on the data -/
theorem argmin_cont {X : Type*} [TopologicalSpace X] {l u g : X → ℝ} {F : X × ℝ → ℝ} (hl : Continuous l) (hu : Continuous u) (hF : Continuous F)
    (h : ∀ x w, w = g x ↔ l x ≤ w ∧ w ≤ u x ∧ ∀ z, l x ≤ z → z ≤ u x → |F (x, w)| ≤ |F (x, z)|) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x0 => (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hg := fun x => (h x (g x)).1 rfl
  have e1 : ∀ᶠ x in 𝓝 x0, l x0 - 1 < l x := hl.continuousAt.eventually (lt_mem_nhds (sub_one_lt _))
  have e2 : ∀ᶠ x in 𝓝 x0, u x < u x0 + 1 := hu.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hK : ∀ᶠ x in U, g x ∈ Set.Icc (l x0 - 1) (u x0 + 1) := hU (by
    filter_upwards [e1, e2] with x a b
    exact ⟨a.le.trans (hg x).1, (hg x).2.1.trans b.le⟩)
  obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map g) (le_principal_iff.2 hK)
  have ty : Tendsto g U (𝓝 y) := hy
  have tx : Tendsto id (U : Filter X) (𝓝 x0) := hU
  have key : y = g x0 := by
    refine (h x0 y).2 ⟨le_of_tendsto_of_tendsto' ((hl.tendsto x0).comp tx) ty fun x => (hg x).1, le_of_tendsto_of_tendsto' ty ((hu.tendsto x0).comp tx) fun x => (hg x).2.1, fun z z1 z2 => ?_⟩
    have cz : Continuous fun x => max (l x) (min (u x) z) := hl.max (hu.min continuous_const)
    have a1 : Tendsto (fun x => |F (x, g x)|) U (𝓝 |F (x0, y)|) := ((hF.abs).tendsto (x0, y)).comp (tx.prodMk_nhds ty)
    have a2 : Tendsto (fun x => |F (x, max (l x) (min (u x) z))|) U (𝓝 |F (x0, max (l x0) (min (u x0) z))|) :=
      ((hF.abs.comp (continuous_id.prodMk cz)).tendsto x0).comp tx
    have a3 := le_of_tendsto_of_tendsto' a1 a2 fun x => (hg x).2.2 _ (le_max_left _ _) (max_le ((hg x).1.trans (hg x).2.1) (min_le_left _ _))
    rwa [min_eq_right z2, max_eq_right z1] at a3
  rw [← key]; exact ty

/-- a value between the first and the last member of a sequence -/
theorem seq_between {s : ℕ → ℝ} {y : ℝ} : ∀ {n : ℕ}, s 0 ≤ y → y < s n → ∃ i < n, s i ≤ y ∧ y < s (i + 1)
  | 0, a, b => absurd b a.not_gt
  | n + 1, a, b => by
    rcases lt_or_ge y (s n) with c | c
    · obtain ⟨i, h, k⟩ := seq_between a c; exact ⟨i, h.trans (Nat.lt_succ_self n), k⟩
    · exact ⟨n, Nat.lt_succ_self n, c, b⟩

/-- **Root functions.** The real zeros of a family of monic polynomials are among the values of finitely many continuous definable functions g₀ ≤ g₁ ≤ … on the whole space of the parameters. -/
theorem nodes [Finite k] : ∀ (d : ℕ) {Q : (k → ℝ) → ℝ[X]}, Fam Q d → ∃ g : ℕ → (k → ℝ) → ℝ, (∀ i, Continuous (g i)) ∧ (∀ i, DF (g i)) ∧ (∀ x, Monotone fun i => g i x) ∧
    ∀ x y, (Q x).eval y = 0 → ∃ i < d, g i x = y
  | 0, Q, h => ⟨fun _ _ => 0, fun _ => continuous_const, fun _ => by simpa using DF.rat (k := k) 0, fun _ => monotone_const, fun x y hy => by
      rw [(h.mon x).natDegree_eq_zero.1 (h.deg x), eval_one] at hy; exact absurd hy one_ne_zero⟩
  | d + 1, Q, h => by
    obtain ⟨c, c1, c2, c3, c4⟩ := nodes d h.der
    -- the bound
    let M : (k → ℝ) → ℝ := fun x => 1 + ∑ i ∈ Finset.range (d + 1), |(Q x).coeff i| + ∑ i ∈ Finset.range d, |c i x|
    have Mc : Continuous M := (continuous_const.add (continuous_finsetSum _ fun i _ => (h.cont i).abs)).add (continuous_finsetSum _ fun i _ => (c1 i).abs)
    have Md : DF M := by
      have := ((DF.rat (k := k) 1).add (DF.sum (Finset.range (d + 1)) fun i => (h.df i).abs)).add (DF.sum (Finset.range d) fun i => (c2 i).abs)
      rwa [Rat.cast_one] at this
    have s1 : ∀ x, 0 ≤ ∑ i ∈ Finset.range (d + 1), |(Q x).coeff i| := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have s2 : ∀ x, 0 ≤ ∑ i ∈ Finset.range d, |c i x| := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have M0 : ∀ x, 0 < M x := fun x => by have := s1 x; have := s2 x; show 0 < 1 + _ + _; linarith
    have Mb : ∀ x i, i < d → |c i x| ≤ M x := fun x i hi => by
      have := Finset.single_le_sum (f := fun i => |c i x|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hi)
      have := s1 x; show _ ≤ 1 + _ + _; linarith
    have Mr : ∀ x y, (Q x).eval y = 0 → |y| < M x := fun x y hy => by
      have a := IsRoot.norm_lt_cauchyBound (h.mon x).ne_zero hy
      have b : ((cauchyBound (Q x) : NNReal) : ℝ) ≤ 1 + ∑ i ∈ Finset.range (d + 1), |(Q x).coeff i| := by
        rw [cauchyBound, (h.mon x).leadingCoeff, nnnorm_one, div_one, h.deg, NNReal.coe_add, NNReal.coe_one, add_comm]
        refine add_le_add_right ?_ 1
        have : Finset.sup (Finset.range (d + 1)) (fun i => ‖(Q x).coeff i‖₊) ≤ ∑ i ∈ Finset.range (d + 1), ‖(Q x).coeff i‖₊ :=
          Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖(Q x).coeff i‖₊) (fun _ _ => zero_le) hi
        have := NNReal.coe_le_coe.2 this
        rw [NNReal.coe_sum] at this; simpa using this
      have := s2 x; show _ < 1 + _ + _
      have a : ‖y‖ < _ := NNReal.coe_lt_coe.2 a
      rw [Real.norm_eq_abs] at a; linarith
    -- the ends of the intervals
    let e : ℕ → (k → ℝ) → ℝ := fun i => match i with | 0 => fun x => -M x | i + 1 => if i < d then c i else M
    have ec : ∀ i, Continuous (e i) := by
      rintro (_ | i)
      · exact Mc.neg
      · show Continuous (if i < d then c i else M); split_ifs; exacts [c1 i, Mc]
    have ed : ∀ i, DF (e i) := by
      rintro (_ | i)
      · have := (DF.rat (k := k) 0).sub Md; simpa using this
      · show DF (if i < d then c i else M); split_ifs; exacts [c2 i, Md]
    have es : ∀ i x, e (i + 1) x = if i < d then c i x else M x := fun i x => by show (if i < d then c i else M) x = _; split_ifs <;> rfl
    have em : ∀ x, Monotone fun i => e i x := fun x => monotone_nat_of_le_succ fun i => by
      rcases i with _ | i
      · rw [es]; show -M x ≤ _
        split_ifs with q
        · exact (abs_le.1 (Mb x _ q)).1
        · linarith [M0 x]
      · rw [es, es]; split_ifs with q q' q'
        · exact c3 x (Nat.le_succ i)
        · exact (abs_le.1 (Mb x _ q)).2
        · omega
        · exact le_rfl
    -- on each interval the polynomial is injective
    have inj : ∀ i x a b, e i x ≤ a → a < b → b ≤ e (i + 1) x → (Q x).eval a ≠ (Q x).eval b := fun i x a b h1 h2 h3 eq => by
      obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero h2 (Q x).continuous.continuousOn eq fun y _ => (Q x).hasDerivAt y
      obtain ⟨n, hn, q⟩ := c4 x z (by rw [eval_mul, hz', mul_zero])
      have q' : e (n + 1) x = z := by rw [es, ite_eq_left hn, q]
      rcases le_total (n + 1) i with r | r
      · have := em x r; dsimp only at this; linarith [hz.1]
      · rcases r.eq_or_lt with r | r
        · rw [← r] at q'; linarith [hz.1]
        · have := em x (Nat.succ_le_of_lt r); dsimp only at this; linarith [hz.2]
    -- the point where |Q| is least
    have ex : ∀ i x, ∃ w, e i x ≤ w ∧ w ≤ e (i + 1) x ∧ ∀ z, e i x ≤ z → z ≤ e (i + 1) x → |(Q x).eval w| ≤ |(Q x).eval z| := fun i x => by
      obtain ⟨w, hw, m⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (em x (Nat.le_succ i))) (Q x).continuous.abs.continuousOn
      exact ⟨w, hw.1, hw.2, fun z a b => m ⟨a, b⟩⟩
    have un : ∀ i x w w', (e i x ≤ w ∧ w ≤ e (i + 1) x ∧ ∀ z, e i x ≤ z → z ≤ e (i + 1) x → |(Q x).eval w| ≤ |(Q x).eval z|) →
        (e i x ≤ w' ∧ w' ≤ e (i + 1) x ∧ ∀ z, e i x ≤ z → z ≤ e (i + 1) x → |(Q x).eval w'| ≤ |(Q x).eval z|) → ¬ w < w' := fun i x w w' h1 h2 lt => by
      have ne := inj i x w w' h1.1 lt h2.2.1
      have ab := le_antisymm (h1.2.2 w' h2.1 h2.2.1) (h2.2.2 w h1.1 h1.2.1)
      have op : (Q x).eval w = -(Q x).eval w' := (abs_eq_abs.1 ab).resolve_left ne
      have iv := intermediate_value_uIcc (a := w) (b := w') (f := fun y => (Q x).eval y) (Q x).continuous.continuousOn
      obtain ⟨z, hz, hz0⟩ : (0 : ℝ) ∈ (fun y => (Q x).eval y) '' Set.uIcc w w' := iv (by
        rw [op, Set.mem_uIcc]
        rcases le_total 0 ((Q x).eval w') with q | q
        · left; exact ⟨neg_nonpos.2 q, q⟩
        · right; exact ⟨q, neg_nonneg.2 q⟩)
      rw [Set.uIcc_of_le lt.le] at hz
      have a := h1.2.2 z (h1.1.trans hz.1) (hz.2.trans h2.2.1)
      have hz0 : (Q x).eval z = 0 := hz0
      rw [hz0, abs_zero] at a
      have a0 := abs_nonpos_iff.1 a
      exact ne (by rw [a0] at op ⊢; linarith)
    choose g g1 using ex
    have gu : ∀ i x w, w = g i x ↔ e i x ≤ w ∧ w ≤ e (i + 1) x ∧ ∀ z, e i x ≤ z → z ≤ e (i + 1) x → |(Q x).eval w| ≤ |(Q x).eval z| := fun i x w =>
      ⟨by rintro rfl; exact g1 i x, fun h => le_antisymm (not_lt.1 (un i x _ _ (g1 i x) h)) (not_lt.1 (un i x _ _ h (g1 i x)))⟩
    refine ⟨g, fun i => argmin_cont (F := fun z => (Q z.1).eval z.2) (ec i) (ec (i + 1)) h.evc (gu i), fun i => ?_, fun x => monotone_nat_of_le_succ fun i => (g1 i x).2.1.trans (g1 (i + 1) x).1, fun x y hy => ?_⟩
    · have w : DF fun z : k ⊕ Unit → ℝ => z (.inr ()) := DF.crd _
      have w1 : DF fun z : (k ⊕ Unit) ⊕ Unit → ℝ => z (.inr ()) := DF.crd _
      have w2 : DF fun z : (k ⊕ Unit) ⊕ Unit → ℝ => z (.inl (.inr ())) := DF.crd _
      refine DF.of (P := fun z => e i (fun a => z (.inl a)) ≤ z (.inr ()) ∧ z (.inr ()) ≤ e (i + 1) (fun a => z (.inl a)) ∧
        ∀ t : Unit → ℝ, e i (fun a => z (.inl a)) ≤ t () → t () ≤ e (i + 1) (fun a => z (.inl a)) → |(Q fun a => z (.inl a)).eval (z (.inr ()))| ≤ |(Q fun a => z (.inl a)).eval (t ())|)
        ((Dn.le ((ed i).sub' Sum.inl) w).and ((Dn.le w ((ed (i + 1)).sub' Sum.inl)).and ?_)) fun y v => ?_
      · exact Dn.all (P := fun z : (k ⊕ Unit) ⊕ Unit → ℝ => e i (fun a => z (.inl (.inl a))) ≤ z (.inr ()) → z (.inr ()) ≤ e (i + 1) (fun a => z (.inl (.inl a))) → |(Q fun a => z (.inl (.inl a))).eval (z (.inl (.inr ())))| ≤ |(Q fun a => z (.inl (.inl a))).eval (z (.inr ()))|)
          ((Dn.le ((ed i).sub' fun a => .inl (.inl a)) w1).imp ((Dn.le w1 ((ed (i + 1)).sub' fun a => .inl (.inl a))).imp (Dn.le (h.evd (fun a => DF.crd _) w2).abs (h.evd (fun a => DF.crd _) w1).abs)))
      · rw [gu]
        refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun q t => q (t ()), fun q t => q fun _ => t⟩
    · have b := abs_lt.1 (Mr x y hy)
      have b2 : y < e (d + 1) x := by rw [es, ite_eq_right (lt_irrefl d)]; exact b.2
      obtain ⟨i, hi, q1, q2⟩ := seq_between (s := fun i => e i x) (n := d + 1) b.1.le b2
      exact ⟨i, hi, ((gu i x y).2 ⟨q1, q2.le, fun z _ _ => by rw [hy, abs_zero]; exact abs_nonneg _⟩).symm⟩

end PL.M5.Bd
