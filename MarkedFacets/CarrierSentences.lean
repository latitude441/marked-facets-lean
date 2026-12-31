/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `prisms_are_a_carrier`. Steps 4.b and 4.c give the table of vertices and facets of the prism: each vertex of the top is in exactly d = D + 1 facets, and for each bottom vertex the forms of the facets that contain it
and meet the top have rank d. The table gives (P1), (P2) and (P3) by `carrier_of_tables`.
(2) `truncation_with_small_functions`. Step 7.b holds for all regular e_0, ..., e_(D-1) > 0 with K e_(i+1) ≤ e_i, e_(-1) = 1, for one regular K ≥ 1. By Step 2.c there is a small function ε ≤ 1/K. Take e_i = ε^(i+1).
Powers of a small function are small (`small_pow`), and K ε^(i+2) ≤ ε^(i+1).
(3) `one_facet_top`. Let v be a vertex of the top g, in exactly d facets. For each facet h at v there is a vertex u that is on all other facets at v and not on h (`off_one`): the d - 1 other forms and the vector of v
leave a direction y with h(y) > 0, and v + small y is in the polytope, so it is a combination of vertices with this property. So the d - 1 facets h ≠ g at v cut g in d - 1 different faces, and these are maximal proper
faces of g.
Each maximal proper face of g at v is contained in one of them, so it is one of them. Hence g is simple. The graph of the edges in one face of a polytope is connected (`conn_in`), and g has an edge because it has at
least two vertices.

=== FIDELITY
Printed: "By Steps~\ref{st:prism} and \ref{st:p3} the prisms \eqref{eq:prism} with the vertices of the top as $V_0$ are a carrier."
Printed: "Now consider carriers for which $V_0$ is the set of all vertices of one facet $\Pi$, the \emph{top}. Then (P1) says that all vertices of the top are simple in $X_y$. The top is then a simple $D$-polytope, and
(P2) holds automatically."
Printed: "There are small functions $e_0,\dots,e_{D-1}$ of $y$ such that $X'_y\subseteq X_y$ is a $d$-polytope with a lattice that does not depend on $y$."
Printed: "With the set $V_0$ of all $u_\phi$ the family $X'_y$ is a carrier."
Lean: `prisms_are_a_carrier`: with the hypotheses of Step 4.b, for a small function e, the prisms with the top as V_0 are a `Carrier`, the structure with regular vertices, one lattice, (P1), (P2) and (P3) of
CarrierDefs.lean. The dimension of the prism is D + 1 with D ≥ 2; the paper has d ≥ 4.
`truncation_with_small_functions`: Step 7.b for a non-empty closed basic set S with e_0, ..., e_(D-1) small in the sense of Step 2.c, `Small e`: e(y) = 1/(C(1 + |y|²)^N) with positive integers C, N. In Lean the index is
moved by one, and dimension d = D + 1 ≥ 4. The conclusion `TopFam` is that of `prep_trunc` in Statements.lean.
`one_facet_top`: `IsRidge X V0 G` says that G is a maximal proper face of the facet V0. A D-polytope is simple if each vertex is in exactly D of its facets. The family has regular vertices and one lattice, as in the
definition of a carrier; a single polytope with rational vertices is a case.
No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `prisms_are_a_carrier` STRONGER: already for D ≥ 2 and for any
regular facet forms; that such forms exist is a hypothesis here, and it is Step 2.d. `truncation_with_small_functions` SAME: Steps 7.a and 7.b together for d ≥ 4; that X' lies in X is not a clause, it follows from
e(D + 1) = 0. `small_list` WEAKER: only the list of the small functions; the truncated polytope is in `truncation_with_small_functions`. `one_facet_top` STRONGER: from (P1) and "V_0 is a facet" alone, without (P3), for D ≥ 1.
-/

namespace MarkedFacets.Remarks

section
open Module Matrix Filter Topology PT4.Ari
open PLM3
open PT4.Dm PT4.Dm.Prm PT4.Fp PT4.Fdm PT4.GConv PT4.Mk
open PT4Fin (Eh hom)
open PU6 (IsPolytope IsFace IsCombIso)
open PT4.Dma.C1 (Fc ve)
open PaperM.Car
variable {σ : Type} [Fintype σ] {E0 H0 : Finset (MvPolynomial σ ℚ)} {D : ℕ} {O : Type} [Fintype O]

/-- The vertices of the prism `X_y`: the points `(U c, 1)` of the top, one for each complete flag `c`, and the points `(f_i, 0)` of the bottom. -/
def prismPoints {C : Type} (U : C → Fin D → ℝ) (f : O → Fin D → ℝ) : C ⊕ O → Fin (D + 1) → ℝ := Sum.elim (fun c => Fin.snoc (U c) 1) fun i => Fin.snoc (f i) 0

theorem ve_snoc (u : Fin D → ℝ) (t : ℝ) : ve (Fin.snoc u t : Fin (D + 1) → ℝ) = Prm.em (1, u) t := rfl

/-- **Section 6.1: the prisms (4.3) with the vertices of the top as `V₀` are a carrier.** The hypotheses are those of Step 4.b. -/
theorem prisms_are_a_carrier (hD : 2 ≤ D) (cl : IsClosed (Basic E0 H0)) (F : Basic E0 H0 → O → Fin D → ℝ) (hF : ∀ y, IsPolytope (F y)) (hc : ∀ y y', IsCombIso (F y) (F y') (Equiv.refl O)) (hr : ∀ i k, Reg E0 H0 fun y => F y i k)
    (y0 : Basic E0 H0) (n : Basic E0 H0 → Facets (F y0) → Dual ℝ (Eh D)) (nr : ∀ g, RegF E0 H0 fun y => n y g) (hn : ∀ y g i, 0 ≤ n y g (1, F y i) ∧ (n y g (1, F y i) = 0 ↔ i ∈ g.1)) :
    ∃ e : Basic E0 H0 → ℝ, Small e ∧ ∃ U : Basic E0 H0 → Flags (F y0) → Fin D → ℝ, (∀ c k, Reg E0 H0 fun y => U y c k) ∧ (∀ y, PrismAt (F y0) (F y) (n y) (e y / 2) (U y)) ∧
      Carrier E0 H0 (fun y => prismPoints (U y) (F y)) {v | ∃ c, v = .inl c} := by
  classical
  obtain ⟨e, he, U, Ur, -, ⟨fF, -, -, ⟨c0⟩, -⟩, hP⟩ := prism_table hD cl F hF hc hr y0 n nr hn
  refine ⟨e, he, U, Ur, hP, ?_⟩
  let _ : Fintype (Faces (F y0)) := Fintype.ofFinite _
  have xv : ∀ y v, ve (prismPoints (U y) (F y) v) = Sum.elim (fun c => Prm.em (1, U y c) 1) (fun i => Prm.em (1, F y i) 0) v := fun y v => by rcases v with c | i <;> rfl
  -- the table of the facets does not depend on `y`
  let Z : Option (Faces (F y0) ⊕ Unit) → Flags (F y0) ⊕ O → Prop := fun o v => match v with
    | .inl c => o = some (.inr ()) ∨ ∃ τ i, i < D ∧ τ.1 = c.1 (i + 1) ∧ o = some (.inl τ)
    | .inr i => o = none ∨ ∃ τ : Faces (F y0), i ∈ τ.1 ∧ o = some (.inl τ)
  have tb : ∀ y o v, pf (n y) (e y / 2) o ⬝ᵥ ve (prismPoints (U y) (F y) v) = 0 ↔ Z o v := fun y o v => by
    rw [xv]; rcases v with c | i
    · exact (hP y).atu c o
    · exact (hP y).atf i o
  have P : ∀ y, Pol (fun v => ve (prismPoints (U y) (F y) v)) (pf (n y) (e y / 2)) := fun y => by
    simp only [xv]; exact (hP y).pol
  have top : ∀ v, Z (some (.inr ())) v ↔ ∃ c, v = .inl c := fun v => by
    rcases v with c | i <;> simp [Z]
  have yr : ∀ v k, Reg E0 H0 fun y => prismPoints (U y) (F y) v k := fun v k => by
    rcases v with c | i <;> refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa [prismPoints] using PT4.Fa.Reg.one
    · simpa [prismPoints] using Ur c k
    · simpa [prismPoints] using PT4.Fa.Reg.zero
    · simpa [prismPoints] using hr i k
  have := (carrier_of_tables (by omega) yr P tb (some (.inr ())) (.inl c0) ((top _).2 ⟨c0, rfl⟩) (fun v hv => ?_) fun y a ha z hz => ?_).1
  · convert this using 1; ext v; exact (top v).symm
  · obtain ⟨c, rfl⟩ := (top v).1 hv
    rw [← ((hP y0).ind c).1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun o => ((hP y0).atu c o).symm)
  · rcases a with c | i
    · exact absurd ((top _).2 ⟨c, rfl⟩) ha
    refine (((hP y).seen i).2 z).1 fun o ho => ?_
    obtain ⟨h1, x, hx, h2⟩ := ho
    refine hz o ((tb y o (.inr i)).1 (by rw [xv]; exact h1)) ?_
    -- the point `x` of the top is a combination of vertices of the top
    obtain ⟨c, c0, hc⟩ := (P y).comp _ hx
    have tz : pf (n y) (e y / 2) (some (.inr ())) ⬝ᵥ Prm.em (1, x) 1 = 0 := by
      simp only [dotProduct]
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp [pf, nv, Prm.em]
    have van : ∀ o, pf (n y) (e y / 2) o ⬝ᵥ Prm.em (1, x) 1 = 0 → ∀ v, 0 < c v → Z o v := fun o ho v cv => by
      rw [hc, dotProduct_sum] at ho
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 v) ((P y).nn o v)).1 ho v (Finset.mem_univ v)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (tb y o v).1 ((mul_eq_zero.1 this).resolve_left cv.ne')
    obtain ⟨v, hv⟩ : ∃ v, 0 < c v := by
      by_contra q; push Not at q
      have z : Prm.em (1, x) 1 = (0 : EV (D + 2)) := by
        rw [hc]; exact Finset.sum_eq_zero fun v _ => by rw [le_antisymm (q v) (c0 v), zero_smul]
      exact one_ne_zero (congrFun z 0 : (1 : ℝ) = 0)
    exact ⟨v, van _ tz v hv, van _ h2 v hv⟩
end

/-! ## Step 7.b: the numbers `e_i` can be small functions -/

section
open Module Matrix PT4.Ari
open PL.M6.Trunc
open PT4.Dm
open PT4.GConv (rk)
open PT4.Mk (Cov)
open PT4.Fac (fcv US Ed)
open PT4.Fp (Reg)
open PT4.Jc (Edg TopFam)
variable {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {D : ℕ}

/-- A power of a small function is a small function. -/
theorem small_pow {e : Basic E H → ℝ} (h : PLM3.Small e) (m : ℕ) : PLM3.Small fun y => e y ^ (m + 1) := by
  obtain ⟨C, N, C0, N0, h⟩ := h
  refine ⟨C ^ (m + 1), N * (m + 1), by positivity, by positivity, fun y => ?_⟩
  show e y ^ (m + 1) = _
  rw [h, inv_pow, mul_pow, ← pow_mul]; push_cast; rfl

/-- **Small functions with the condition of Step 7.b.** Let `K ≥ 1` be regular on a closed basic set. There are `e_(-1) = 1`, small functions `e_0, …, e_(D-1)` and `e_D = 0` with `K e_(i+1) ≤ e_i`. In Lean the index is moved by one. -/
theorem small_list (cl : IsClosed (Basic E H)) {K : Basic E H → ℝ} (Kr : Reg E H K) (K1 : ∀ y, 1 ≤ K y) (D : ℕ) :
    ∃ e : ℕ → Basic E H → ℝ, (∀ r, Reg E H (e r)) ∧ (∀ i, i < D → PLM3.Small (e (i + 1))) ∧ ∀ y, Ep D (K y) fun r => e r y := by
  obtain ⟨ε, hε, le⟩ := PLM3.small_below cl (PT4.Fa.Reg.inv Kr fun y => by linarith [K1 y]) fun y => inv_pos.2 (by linarith [K1 y])
  have Kε : ∀ y, K y * ε y ≤ 1 := fun y => by
    have k0 : 0 < K y := by linarith [K1 y]
    calc K y * ε y ≤ K y * (K y)⁻¹ := mul_le_mul_of_nonneg_left (le y) k0.le
      _ = 1 := mul_inv_cancel₀ k0.ne'
  refine ⟨fun r y => if r = 0 then 1 else if r = D + 1 then 0 else ε y ^ r, fun r => ?_, fun i hi => ?_, fun y => ⟨by simp, by simp, fun r hr => ?_, fun r hr => ?_⟩⟩
  · by_cases h : r = 0
    · simpa [h] using PT4.Fa.Reg.one
    · by_cases h' : r = D + 1
      · simpa [h'] using PT4.Fa.Reg.zero
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        have h' : m ≠ D := fun q => h' (by rw [q])
        simpa [h'] using (small_pow hε m).reg
  · have : i + 1 ≠ D + 1 := by omega
    simpa [this, hi.ne] using small_pow hε i
  · have : r ≠ D + 1 := by omega
    simp only [this, ite_false]; split_ifs
    exacts [one_pos, pow_pos (hε.pos y) r]
  · have h1 : r ≠ D + 1 := by omega
    have p0 := hε.pos y
    simp only [Nat.succ_ne_zero, ite_false, h1]
    have pr : 0 < (if r = 0 then 1 else ε y ^ r) := by split_ifs; exacts [one_pos, pow_pos p0 r]
    split_ifs with h2 h3 h3
    · simp
    · simp; exact (pow_pos p0 r).le
    · subst h3; simpa using Kε y
    · rw [pow_succ', ← mul_assoc]; exact mul_le_of_le_one_left (pow_pos p0 r).le (Kε y)

/-- **Step 7.b with small functions.** The statement of Step 7.b over a closed basic set, with the addition that `e_0, …, e_(D-1)` are small functions `(C (1 + |y|²)^N)⁻¹`. -/
theorem truncation_with_small_functions (hD : 3 ≤ D) (ne : (Basic E H).Nonempty) (cl : IsClosed (Basic E H)) {A : Type} [Fintype A] (w : Basic E H → A → Fin (D + 1) → ℝ) (wr : ∀ a k, Reg E H fun y => w y a k) (hw : ∀ y, PU6.IsPolytope (w y)) (wc : ∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl A))
    (Nk : Set (Set A)) (mk : ∀ y, ∀ F ∈ Nk, PT4Fin.IsFacet (w y) F) (dis : ∀ F ∈ Nk, ∀ F' ∈ Nk, ∀ a ∈ F, a ∈ F' → F = F') :
    ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W) (x : Basic E H → U → EV (D + 2)) (l : Basic E H → W → EV (D + 2)) (Z : W → U → Prop) (i : A → U) (Mk : Set W) (e : ℕ → Basic E H → ℝ),
      PL.M6.Prep.Prepared w Nk x l Z i ∧ mA Z Mk = i '' ⋃₀ Nk ∧ (∀ i, i < D → PLM3.Small (e (i + 1))) ∧ (∀ y, Ep D 1 fun r => e r y) ∧
      TopFam E H (fun y => Xv (D := D) (x y) (l y) Z Mk fun r => e r y) (fun y => Wf Z Mk (l y) (rk (x y)) fun r => e r y) (Tb Z Mk D) := by
  obtain ⟨y0, hy0⟩ := ne
  obtain ⟨U, W, _, _, x, l, Z, i, R⟩ := PL.M6.Prep.prep D hD s E H ⟨y0, hy0⟩ A w wr hw wc Nk mk dis
  obtain ⟨h1, h2, h3, h4⟩ := prep_hyp dis R ⟨y0, hy0⟩
  obtain ⟨K, Kr, K1, -, k⟩ := PL.M6.Trunc.trunc hD R.pol R.tab R.xr R.lr ⟨y0, hy0⟩ h2 h3 h4
  obtain ⟨e, er, es, Ee⟩ := small_list cl Kr K1 D
  refine ⟨U, W, inferInstance, inferInstance, x, l, Z, i, _, e, R, h1, es, fun y => ⟨(Ee y).z, (Ee y).t, (Ee y).p, fun r hr => ?_⟩, (k e er Ee).1⟩
  exact (mul_le_mul_of_nonneg_right (K1 y) ((Ee y).nn (by omega))).trans ((Ee y).s r hr)

end

/-! ## Section 6.2: the set `V₀` is one facet -/

section
open Module Matrix
open PT4.Dm (EV Pol)
open PT4.Dma.C1 (Fc ve)
open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (IsFacet)
open PaperM.Car

open PT4.Fp (Reg)
open PT4.Ari
open PT4.Coo (hpoly_ve)
open PT4.Fac (fam_pol)

/-- The facets of the facet `V0`, as sets of vertices: the maximal faces of the polytope that are proper subsets of `V0`. -/
def IsRidge {W : Type} {d : ℕ} (x : W → Fin d → ℝ) (V0 G : Set W) : Prop := IsFace x G ∧ G ⊆ V0 ∧ G ≠ V0 ∧ ∀ G', IsFace x G' → G ⊆ G' → G' ⊆ V0 → G' = G ∨ G' = V0

/-- At a vertex that is in exactly `m + 1` facets of a polytope of dimension `m + 1`: for each facet `h` at `v` there is a vertex that is not on `h` and is on all other facets at `v`. -/
theorem off_one {W Φ : Type} [Fintype W] [Fintype Φ] {m : ℕ} {x : W → EV (m + 2)} {l : Φ → EV (m + 2)} {Z : Φ → W → Prop} (P : Pol x l) (tb : ∀ f v, l f ⬝ᵥ x v = 0 ↔ Z f v) {v : W} (c : Nat.card {f // Z f v} = m + 1) {h : Φ} (hv : Z h v) :
    ∃ u, ¬ Z h u ∧ ∀ f, Z f v → f ≠ h → Z f u := by
  classical
  let I := {f : {f // Z f v} // f ≠ ⟨h, hv⟩}
  have cI : Fintype.card I = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, c]; omega
  let T : EV (m + 2) →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun f => { toFun := fun y => l f.1.1 ⬝ᵥ y, map_add' := dotProduct_add _, map_smul' := fun r y => by simp [dotProduct_smul] }
  have xT : x v ∈ LinearMap.ker T := funext fun f => (tb _ _).2 f.1.2
  -- a second vector in the kernel
  obtain ⟨y, yT, yn⟩ : ∃ y ∈ LinearMap.ker T, y ∉ Submodule.span ℝ {x v} := by
    by_contra q; push Not at q
    have a := Submodule.finrank_mono (show LinearMap.ker T ≤ Submodule.span ℝ {x v} from q)
    have b := T.finrank_range_add_finrank_ker
    have d : finrank ℝ (LinearMap.range T) ≤ m := (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card, cI])
    have e := finrank_span_le_card (R := ℝ) ({x v} : Set (EV (m + 2)))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at e
    rw [Module.finrank_fin_fun] at b
    omega
  have yT : ∀ f, Z f v → f ≠ h → l f ⬝ᵥ y = 0 := fun f hf n => congrFun yT (⟨⟨f, hf⟩, fun q => n (congrArg Subtype.val q)⟩ : I)
  have yh : l h ⬝ᵥ y ≠ 0 := fun q => by
    obtain ⟨r, hr⟩ := P.kv v y fun f hf => by
      by_cases n : f = h
      · rw [n]; exact q
      · exact yT f ((tb f v).1 hf) n
    exact yn (hr ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  -- choose the sign
  obtain ⟨y, yT, yh⟩ : ∃ y, (∀ f, Z f v → f ≠ h → l f ⬝ᵥ y = 0) ∧ 0 < l h ⬝ᵥ y := by
    rcases lt_or_gt_of_ne yh with q | q
    · exact ⟨-y, fun f hf n => by rw [dotProduct_neg, yT f hf n, neg_zero], by rw [dotProduct_neg]; linarith⟩
    · exact ⟨y, yT, q⟩
  let M := ∑ f, |l f ⬝ᵥ y| / l f ⬝ᵥ x v
  have nn : ∀ f, 0 ≤ l f ⬝ᵥ (M • x v + y) := fun f => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases (P.nn f v).eq_or_lt with q | q
    · rw [← q, mul_zero, zero_add]
      by_cases n : f = h
      · rw [n]; exact yh.le
      · exact (yT f ((tb f v).1 q.symm) n).ge
    · have a : |l f ⬝ᵥ y| / l f ⬝ᵥ x v ≤ M := Finset.single_le_sum (f := fun f => |l f ⬝ᵥ y| / l f ⬝ᵥ x v) (fun f _ => div_nonneg (abs_nonneg _) (P.nn f v)) (Finset.mem_univ f)
      have b := mul_le_mul_of_nonneg_right a q.le
      rw [div_mul_cancel₀ _ q.ne'] at b
      have := neg_abs_le (l f ⬝ᵥ y); linarith
  obtain ⟨c, c0, hc⟩ := P.comp _ nn
  have ev : ∀ f, l f ⬝ᵥ (M • x v + y) = ∑ u, c u * l f ⬝ᵥ x u := fun f => by rw [hc, dotProduct_sum]; exact Finset.sum_congr rfl fun u _ => by rw [dotProduct_smul, smul_eq_mul]
  have vh := (tb h v).2 hv
  obtain ⟨u, hu⟩ : ∃ u, 0 < c u * l h ⬝ᵥ x u := by
    by_contra q; push Not at q
    have := ev h
    rw [dotProduct_add, dotProduct_smul, vh, smul_zero, zero_add] at this
    exact absurd (Finset.sum_nonpos fun u _ => q u) (by rw [← this]; exact not_le.2 yh)
  have cu : c u ≠ 0 := fun q => by rw [q, zero_mul] at hu; exact lt_irrefl _ hu
  refine ⟨u, fun q => by rw [(tb h u).2 q, mul_zero] at hu; exact lt_irrefl _ hu, fun f hf n => ?_⟩
  have := ev f
  rw [dotProduct_add, dotProduct_smul, (tb f v).2 hf, smul_zero, zero_add, yT f hf n] at this
  exact (tb f u).1 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (c0 u) (P.nn f u)).1 this.symm u (Finset.mem_univ u))).resolve_left cu)

/-- **Section 6.2.** Let `X_y`, `y ∈ S`, be a family of `d`-polytopes, `d = D + 1`, with regular vertices and one face lattice, and let `V₀` be the set of the vertices of one facet, the top. Let (P1) hold: each vertex of the top is in exactly `d` facets. Then the top is a simple `D`-polytope: each of its vertices is in exactly `D` of its facets. And (P2) holds:
the graph of the vertices in `V₀` and of the edges with both ends in `V₀` is connected and has an edge. -/
theorem one_facet_top {s : Type} {E H : Finset (MvPolynomial s ℚ)} {D : ℕ} (hD : 1 ≤ D) {W : Type} [Fintype W] {X : Basic E H → W → Fin (D + 1) → ℝ} (poly : ∀ y, IsPolytope (X y)) (same : ∀ y y', IsCombIso (X y) (X y') (Equiv.refl W))
    (reg : ∀ v k, Reg E H fun y => X y v k) {V0 : Set W} (h0 : ∀ y, IsFacet (X y) V0) (p1 : ∀ y, ∀ v ∈ V0, Nat.card {F : Set W // IsFacet (X y) F ∧ v ∈ F} = D + 1) (y : Basic E H) :
    (∀ v ∈ V0, Nat.card {G : Set W // IsRidge (X y) V0 G ∧ v ∈ G} = D) ∧ (∀ v ∈ V0, ∀ v' ∈ V0, Relation.ReflTransGen (Eg (X y) V0) v v') ∧ ∃ v v', Eg (X y) V0 v v' := by
  classical
  have xr : ∀ v a, Reg E H fun y => ve (X y v) a := fun v a => by
    refine Fin.cases ?_ (fun k => ?_) a
    · exact PT4.Fa.Reg.one
    · exact reg v k
  have neW : Nonempty W := by
    by_contra q; rw [not_nonempty_iff] at q
    exact (h0 y).2.1 (Set.eq_univ_of_forall fun v => isEmptyElim v)
  obtain ⟨Φ, i, l, Z, P, tb, -, cl⟩ := fam_pol (n := D + 2) (x := fun y v => ve (X y v)) (L := {Z | IsFace (X y) Z}) xr y (fun y => (hpoly_ve (poly y)).1) (fun y' Z => (fc_ve _ _).trans (by simpa using same y' y Z)) (empty_face _) fun a => PT4Fin.face_vertex _ (poly y).2 a
  have P := P y; have tb := tb y
  obtain ⟨f0, hf0⟩ := facet_zero P tb (h0 y)
  have ct : ∀ v ∈ V0, Nat.card {f // Z f v} = D + 1 := fun v hv => (card_tab P tb v).trans (p1 y v hv)
  have fcz : ∀ f, IsFace (X y) {v | Z f v} := fun f => (zero_facet P tb f).1
  have int : ∀ {A B : Set W}, IsFace (X y) A → IsFace (X y) B → IsFace (X y) (A ∩ B) := fun {A B} hA hB => (fc_ve _ _).1 (closure_of P tb fun w hw => by
    by_cases h : w ∈ A
    · obtain ⟨f, f1, f2⟩ := cl B hB w fun q => hw ⟨h, q⟩
      exact ⟨f, fun b hb => f1 b hb.2, f2⟩
    · obtain ⟨f, f1, f2⟩ := cl A hA w h
      exact ⟨f, fun b hb => f1 b hb.1, f2⟩)
  -- a vertex exists in the top
  obtain ⟨g0, hg0⟩ : V0.Nonempty := by
    by_contra q; rw [Set.not_nonempty_iff_eq_empty] at q
    have h1 := (h0 y).2.2 _ (PT4Fin.face_vertex _ (poly y).2 neW.some) (by rw [q]; exact Set.empty_subset _)
    rcases h1 with h1 | h1
    · rw [q] at h1; exact Set.singleton_ne_empty _ h1
    · -- then there is only one vertex, and it does not span
      have hs := (hpoly_ve (poly y)).1
      have sub : Set.range (fun v => ve (X y v)) ⊆ {ve (X y neW.some)} := by
        rintro _ ⟨v, rfl⟩
        have : v ∈ ({neW.some} : Set W) := h1 ▸ Set.mem_univ v
        rw [Set.mem_singleton_iff.1 this]; rfl
      have a := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) sub)
      have e := finrank_span_le_card (R := ℝ) ({ve (X y neW.some)} : Set (EV (D + 2)))
      simp only [Set.toFinset_singleton, Finset.card_singleton] at e
      rw [hs, finrank_top, Module.finrank_fin_fun] at a
      omega
  refine ⟨fun v hv => ?_, ?_⟩
  · have vf0 := (hf0 v).2 hv
    have off := fun {h} hv' => off_one P tb (ct v hv) (h := h) hv'
    have cI : Nat.card {f : {f // Z f v} // f ≠ ⟨f0, vf0⟩} = D := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, ct v hv]; omega
    refine Eq.trans ?_ cI
    -- the facets of the top at `v` are the other facets at `v`, cut with the top
    have rid : ∀ f, Z f v → f ≠ f0 → IsRidge (X y) V0 ({u | Z f u} ∩ V0) := fun f fv n => by
      refine ⟨int (fcz f) (h0 y).1, Set.inter_subset_right, fun q => ?_, fun G hG sub le => ?_⟩
      · obtain ⟨u, u1, u2⟩ := off fv
        have : u ∈ {u | Z f u} ∩ V0 := by rw [q]; exact (hf0 u).1 (u2 f0 vf0 n.symm)
        exact u1 this.1
      · by_cases e : G = V0
        · exact .inr e
        left
        obtain ⟨w, w1, w2⟩ : ∃ w ∈ V0, w ∉ G := by by_contra q; push Not at q; exact e (le.antisymm q)
        obtain ⟨h, h1, h2⟩ := cl G hG w w2
        have hfe : h = f := by
          by_contra q
          obtain ⟨u, u1, u2⟩ := off (h1 v (sub ⟨fv, hv⟩))
          exact u1 (h1 u (sub ⟨u2 f fv (Ne.symm q), (hf0 u).1 (u2 f0 vf0 fun q' => h2 (q' ▸ (hf0 w).2 w1))⟩))
        exact Set.Subset.antisymm (fun u hu => ⟨hfe ▸ h1 u hu, le hu⟩) sub
    refine (Nat.card_congr (Equiv.ofBijective (fun f : {f : {f // Z f v} // f ≠ ⟨f0, vf0⟩} => (⟨{u | Z f.1.1 u} ∩ V0, rid f.1.1 f.1.2 fun q => f.2 (Subtype.ext q), f.1.2, hv⟩ : {G : Set W // IsRidge (X y) V0 G ∧ v ∈ G})) ⟨?_, ?_⟩)).symm
    · rintro ⟨⟨f, fv⟩, fn⟩ ⟨⟨g, gv⟩, gn⟩ h
      have h : {u | Z f u} ∩ V0 = {u | Z g u} ∩ V0 := congrArg Subtype.val h
      by_contra q
      have q : f ≠ g := fun q' => q (Subtype.ext (Subtype.ext q'))
      obtain ⟨u, u1, u2⟩ := off gv
      have : u ∈ {u | Z f u} ∩ V0 := ⟨u2 f fv q, (hf0 u).1 (u2 f0 vf0 fun q' => gn (Subtype.ext q'.symm))⟩
      rw [h] at this; exact u1 this.1
    · rintro ⟨G, ⟨G1, G2, G3, G4⟩, vG⟩
      obtain ⟨w, w1, w2⟩ : ∃ w ∈ V0, w ∉ G := by by_contra q; push Not at q; exact G3 (G2.antisymm q)
      obtain ⟨h, h1, h2⟩ := cl G G1 w w2
      refine ⟨⟨⟨h, h1 v vG⟩, fun q => h2 (by have e : h = f0 := congrArg Subtype.val q; rw [e]; exact (hf0 w).2 w1)⟩, Subtype.ext ?_⟩
      rcases G4 _ (int (fcz h) (h0 y).1) (fun u hu => ⟨h1 u hu, G2 hu⟩) Set.inter_subset_right with r | r
      · exact r
      · have : w ∈ {u | Z h u} ∩ V0 := by rw [r]; exact w1
        exact absurd this.1 h2
  · obtain ⟨q, hq⟩ := P.pos
    have con : ∀ v ∈ V0, ∀ v' ∈ V0, Relation.ReflTransGen (Eg (X y) V0) v v' := fun v hv v' hv' => by
      refine Relation.ReflTransGen.mono (fun a b h => ?_) _ _ (PT4.NocE.conn_in P tb {f0} q (v := v) (w := v') (by rintro _ rfl; exact (hf0 v).2 hv) (by rintro _ rfl; exact (hf0 v').2 hv') (hq v) (hq v'))
      refine ⟨(hf0 a).1 (h.2.1.1 f0 rfl), (hf0 b).1 (h.2.2.1 f0 rfl), h.1.1, (fc_ve _ _).1 (closure_of P tb fun w hw => ?_)⟩
      by_contra k; push Not at k
      exact hw (h.1.2 w fun f h1 h2 => k f (by rintro b (rfl | rfl) <;> assumption))
    refine ⟨con, ?_⟩
    obtain ⟨g1, h1, h2⟩ : ∃ g1 ∈ V0, g1 ≠ g0 := by
      have : Nontrivial {f // Z f g0} := by rw [← Finite.one_lt_card_iff_nontrivial, ct g0 hg0]; omega
      obtain ⟨⟨f1, hf1⟩, n1⟩ := exists_ne (⟨f0, (hf0 g0).2 hg0⟩ : {f // Z f g0})
      obtain ⟨u, u1, u2⟩ := off_one P tb (ct g0 hg0) hf1
      exact ⟨u, (hf0 u).1 (u2 f0 ((hf0 g0).2 hg0) fun q => n1 (Subtype.ext q.symm)), fun q => u1 (q ▸ hf1)⟩
    rcases (con g0 hg0 g1 h1).cases_head with k | ⟨c, k, -⟩
    · exact absurd k.symm h2
    · exact ⟨g0, c, k⟩
end

end MarkedFacets.Remarks
