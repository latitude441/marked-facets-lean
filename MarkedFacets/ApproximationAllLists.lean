/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.Approximation
public import Library.Restrict.Slack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Step 7.c (b) for each number of marked facets

* `extRealC_all` : Step 7.c (b) for closed S and a continuous semialgebraic family, for each number m ≥ 0 of marked facets.
* `extRealK_all` : the same for compact S and a continuous family.

The statements `MarkedFacets.extRealC` and `MarkedFacets.extRealK` have m ≥ 2. The cases m = 0 and m = 1 are only in this file; the proof treats all m together.

=== NOTATION
The numbers of statements are the numbers of the paper on marked facets. `Basic E H` = S, `J` is the set of the marked facets, m = |J|, `g y j v` is the vector v of F_(j,y) in R^5. `ExtM F l g` says: there is a family X_y of 4-polytopes (given by the cones in R^5) with one lattice, with vectors and
facet forms in the class F of functions on S, such that the F_(j,y) are pairwise disjoint facets of X_y, with the forms l_j. `CD` is the class of the continuous semialgebraic functions. `RealizedM` is "realized" of Definition 1.5.

=== HAND PROOF
The proof for m ≥ 2 (`Library/FacetsJointCompact`) approximates the unmarked vertices and the forms by functions that are regular on one model, and then uses Theorem D (one lattice) for the family on this model. Theorem D permits each set of marked facets, also the empty one. It gives a 4-polytope P with M(P) = S', an
injective map e from the vertices of the marked facets to the vertices of P, and one linear bijection for each realization w that takes the vectors of w at the marked vertices to positive multiples of those of F_y.
The number m ≥ 2 is used at one place only: e(F_j) must not be the set of all vertices of P. For m ≥ 2 a second facet has another vertex. For each m the following reason is enough (`range_ne_univ`). The vectors (1, w_a) of all vertices a of the 4-polytope P span R^5. The vectors of F_(j,y) span a space of
dimension 4. If all vertices were in e(F_j), then the linear bijection would take R^5 into this space of dimension 4, a contradiction. For m = 0 there is nothing to prove at this place.
So e(F_j) is a proper face whose vectors have rank 4, that is, a facet (`jf_facet`). The other steps do not use m. Part (a) (`realModel`), which holds for each m, takes the result from the model back to S.

=== FIDELITY
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `extRealC_all` SAME. `extRealK_all` SAME. Facet forms and exact vertex vectors are asked for as data. That a printed family always supplies them (Step 2.d and a positive rescaling) is a
remark by hand, not a Lean statement.

The printed text:
\begin{step}{models and approximation}\label{st:approx}
\begin{enumerate}
\item[(a)] If the pull-back of a regular family of systems to a model $\theta\colon S'\to S$ is realized, then the family is realized.
\item[(b)] Let $S$ be closed, and let $X_y$, $y\in S$, be a continuous semialgebraic family of $4$-polytopes with one lattice and with pairwise disjoint facets $F_{1,y},\dots,F_{m,y}$ that form a regular family of systems. Then this family of systems is realized. If $S$ is compact, the word ``semialgebraic'' can be dropped.
\end{enumerate}
\end{step}

The Lean statements in words:
* extRealC_all : let S be a non-empty closed basic set, J a finite set (also empty or with one element), F_y a family of lists with regular coordinates, each list the vertex vectors of a 3-polytope with a fixed face list. Let F_y be the marked facets, pairwise disjoint, of a family X_y of 4-polytopes with one
  lattice whose vectors and facet forms are continuous and semialgebraic in y. Then F_y is realized.
* extRealK_all : the same for compact S, with "continuous" for "continuous and semialgebraic".
Differences: S is not empty (the paper has this in its theorems; the empty S is not realized, because M(P) is not empty); the facet forms of X_y are a part of the data and are in the same class of functions; the 4-polytope X_y is given by its cone in R^5. Part (a) is `MarkedFacets.realModel`.
No published theorem is a hypothesis.
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace MarkedFacets.AllLists

open PT4.Jp PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf

/-- the vertices of a marked facet are not all vertices of the 4-polytope -/
theorem range_ne_univ {U V : Type} {L : Set (Set V)} {g : V → EV 5} (K : Fac3 L g) {w : U → Fin 4 → ℝ} (hw : PU6.IsPolytope w) {e : V → U}
    {T : PT4Fin.Eh 4 ≃ₗ[ℝ] EV 5} {k : V → ℝ} (h : ∀ v, 0 < k v ∧ T (PT4Fin.hom w (e v)) = k v • g v) : Set.range e ≠ Set.univ := fun q => by
  have h5 : finrank ℝ (Submodule.span ℝ (PT4Fin.hom w '' Set.univ)) = 4 + 1 := PT4.GConv.rk_univ hw
  have le : (Submodule.span ℝ (PT4Fin.hom w '' Set.univ)).map T.toLinearMap ≤ Submodule.span ℝ (Set.range g) := by
    rw [Submodule.map_span, Submodule.span_le, ← q]
    rintro _ ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    show T (PT4Fin.hom w (e v)) ∈ _
    rw [(h v).2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  have := Submodule.finrank_mono le
  rw [LinearEquiv.finrank_map_eq T, h5, K.rk] at this
  omega

/-- an explicit extension gives "realized", for each number of marked facets -/
theorem extReal {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
    {g : Basic E H → ∀ j, V j → EV 5} {l : J → Basic E H → EV 5} (K : ∀ y j, Fac3 (L j) (g y j)) (X : ExtM {f | Expl E H f} l g) : RealizedM E H L g := by
  obtain ⟨W, Φ, _, _, x, m, Z, i, f, P, q1, q2, q3, q4, q5⟩ := X
  classical
  let y00 : Basic E H := ⟨_, ne.some_mem⟩
  -- a model on which the family is regular
  let ix := (W × Fin 5) ⊕ (Φ × Fin 5)
  let τ := Fintype.equivFin ix
  let φ : ix → Basic E H → ℝ := Sum.elim (fun q y => x y q.1 q.2) fun q y => m y q.1 q.2
  obtain ⟨s', _, E', H', θ, -, hθ, hr⟩ := PT4.Jm.modelEx s E H (Fintype.card ix) (fun n => φ (τ.symm n)) fun n => by
    rcases τ.symm n with q | q
    exacts [P.xr q.1 q.2, P.lr q.1 q.2]
  have xr : ∀ w a, Reg E' H' fun y => x (θ y) w a := fun w a => by simpa [φ] using hr (τ (.inl (w, a)))
  have lr : ∀ F a, Reg E' H' fun y => m (θ y) F a := fun F a => by simpa [φ] using hr (τ (.inr (F, a)))
  have ne' : (Basic E' H').Nonempty := ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩
  -- each facet has a vertex
  have nV : ∀ j, Nonempty (V j) := fun j => by
    by_contra h
    rw [not_nonempty_iff] at h
    have k : ∀ y, ∃ c : ℝ, y = c • m y00 (f j) := fun y => (P.pol y00).kf (f j) y fun w hw => by
      obtain ⟨v, -⟩ := (q3 j w).1 ((P.tab y00 _ _).1 hw); exact (h.false v).elim
    obtain ⟨c, hc⟩ := k (Pi.single 0 1)
    obtain ⟨c', hc'⟩ := k (Pi.single 1 1)
    have a0 : 1 = c * m y00 (f j) 0 := by simpa using congrFun hc 0
    have a1 : 0 = c * m y00 (f j) 1 := by simpa using congrFun hc 1
    have b1 : 1 = c' * m y00 (f j) 1 := by simpa using congrFun hc' 1
    rcases mul_eq_zero.1 a1.symm with r | r
    · rw [r, zero_mul] at a0; exact one_ne_zero a0
    · rw [r, mul_zero] at b1; exact one_ne_zero b1
  have fi : ∀ a b, f a = f b → a = b := fun a b h => by
    by_contra n
    obtain ⟨v⟩ := nV a
    have := (q3 a (i a v)).2 ⟨v, rfl⟩
    exact q5 a b n _ this (h ▸ this)
  let Mk : Set Φ := Set.range f
  have mm : ∀ j v, ∃ F ∈ Mk, Z F (i j v) := fun j v => ⟨f j, ⟨j, rfl⟩, (q3 j _).2 ⟨v, rfl⟩⟩
  obtain ⟨U, _, Q, e, ei, r1, r2, r3, r4, r5⟩ := facetJoin s' E' H' ne' W Φ (fun y => x (θ y)) (fun y => m (θ y)) Z (fun y => P.pol _) (fun y => P.tab _) xr lr Mk (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ w h h'
    by_contra n
    exact q5 a b (fun q => n (q ▸ rfl)) w h h')
  let e0 : ∀ j, V j → U := fun j v => e ⟨i j v, mm j v⟩
  have ei0 : ∀ j, Function.Injective (e0 j) := fun j a b q => q4 j (congrArg Subtype.val (ei q))
  have e01 : ∀ a b, a ≠ b → ∀ v v', e0 a v ≠ e0 b v' := fun a b n v v' q => by
    have q : i a v = i b v' := congrArg Subtype.val (ei q)
    exact q5 a b n _ ((q3 a _).2 ⟨v, rfl⟩) ((q3 b _).2 ⟨v', q⟩)
  have jo : ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ.toEquiv ∧ (∀ (w : PT4.G.Real (Q y0)) (y : Basic E' H'), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointM (g (θ (Θ (PT4.G.cl w)))) w.1 e0 := fun y0 => by
    obtain ⟨Θ, t1, t2, t3⟩ := r5 y0
    refine ⟨Θ, t1, t2, fun w => ?_⟩
    obtain ⟨T, c, hc⟩ := t3 w
    exact ⟨T, fun j v => c ⟨i j v, mm j v⟩, fun j v => ⟨(hc _).1, by rw [(hc _).2, q1]⟩⟩
  have r0 : ∀ j y, PU6.IsFace (Q y) (Set.range (e0 j)) := fun j y => by
    have := r4 (f j) ⟨j, rfl⟩ {a | Z (f j) a} (fun a h => h) (fun v hv => hv (f j) fun a h => h) y
    convert this using 1
    ext u; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, (q3 j _).2 ⟨v, rfl⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, h, rfl⟩; obtain ⟨v, rfl⟩ := (q3 j a).1 h; exact ⟨v, rfl⟩
  have sf : ∀ y, ∃ y1, JointM (g y1) (Q y) e0 := fun y => by
    obtain ⟨Θ, -, -, t⟩ := jo y
    exact ⟨_, t ⟨Q y, r1 y, r2 y y⟩⟩
  have n0 : ∀ y j, Set.range (e0 j) ≠ Set.univ := fun y j => by
    obtain ⟨y1, T, k, h1⟩ := sf y
    exact range_ne_univ (K y1 j) (r1 y) (h1 j)
  refine ⟨U, inferInstance, fun y => Q (θ.symm y), e0, s', inferInstance, E', H', θ, hθ, fun u k => ?_, fun y => r1 _, fun y y' => r2 _ _, ei0, e01, fun y j => ?_, fun y j Y => ?_, fun y0 => ?_⟩
  · simpa using r3 u k
  · obtain ⟨y1, T, k, h1⟩ := sf (θ.symm y)
    exact jf_facet (K y1 j) (h1 j) (r0 j _) (n0 (θ.symm y) j)
  · obtain ⟨y1, T, k, h1⟩ := sf (θ.symm y)
    exact jf_face (K y1 j) (ei0 j) (h1 j) (r0 j _) Y
  · obtain ⟨Θ, t1, t2, t3⟩ := jo (θ.symm y0)
    refine ⟨Θ.trans θ, ⟨Θ, t1, rfl⟩, fun w y => ?_, fun w => t3 w⟩
    rw [← t2]; show θ (Θ _) = y ↔ _; rw [Homeomorph.eq_symm_apply]

/-- **Step 7.c (b)** for closed `S`, for each number `m = |J| ≥ 0` of marked facets. -/
theorem extRealC_all (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (cl : IsClosed (Basic E H)) (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5) (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j))
    (X : ExtM (CD (Basic E H)) l g) : RealizedM E H L g := by
  have : Nonempty (Basic E H) := ne.to_subtype
  obtain ⟨I, _, h, δ, h1, h2, h3, h4⟩ := ext_move (PT4.Jf.cd_cls _) X
  obtain ⟨s', _, E', H', θ, hθ, p, p1, p2⟩ := PT4.Cx.apxN s E H cl I h δ h1 h2 h3
  obtain ⟨l', X'⟩ := h4 _ θ _ (PT4.Jl.expl_cls E' H') (fun j v a => .reg (PT4.Jm.pullM hθ (gr j v a))) p (fun i => .reg (p1 i)) p2
  exact realModel s s' E H E' H' θ hθ J V L g (extReal ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩ (fun y => K _) X')

/-- **Step 7.c (b)** for compact `S`, without "semialgebraic", for each number `m = |J| ≥ 0` of marked facets. -/
theorem extRealK_all (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (ne : (Basic E H).Nonempty) (cS : IsCompact (Basic E H)) (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5) (gr : ∀ j v a, Reg E H fun y => g y j v a) (K : ∀ y j, Fac3 (L j) (g y j))
    (X : ExtM {f | Continuous f} l g) : RealizedM E H L g := by
  have : Nonempty (Basic E H) := ne.to_subtype
  obtain ⟨l', X'⟩ := ext_apx (PT4.Jl.cont_cls _) (apx_cont cS) (fun j v a => .reg (gr j v a)) X
  exact extReal ne K X'

/-- the statement with at least two facets is a special case -/
example : ExtRealC := fun s _ E H ne cl J _ _ V _ L g l gr K X => extRealC_all s E H ne cl J V L g l gr K X

example : ExtRealK := fun s _ E H ne cS J _ _ V _ L g l gr K X => extRealK_all s E H ne cS J V L g l gr K X

end MarkedFacets.AllLists
