/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.SolutionSystems
public import Library.FacetsJointBounded.EnoughFromWeld
public import Library.FacetsJointCompact.Exact
public import Library.FacetsJointCompact.ExtensionReal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let S be compact and basic, and let F be a realized regular family. By Theorem G(a) the joint frame map is homotopic to a constant. The proof of Theorem G gives, over S itself, a continuous family of polytopes with one face lattice in which
the marked facets are the given regular vectors and only the other vertices are continuous functions of y. These other vertices lie in no marked facet, and each small change of them can be corrected: there are a positive continuous function δ
and finitely many continuous functions h_i such that every choice of functions p_i with |p_i - h_i| ≤ δ gives such a family again, with regular forms if the p_i are regular (`ext_move_reg`). As S is compact, δ has a positive minimum, and by the theorem of
Stone and Weierstrass there are rational polynomials p_i that close to the h_i. So the whole family is regular on S. Theorem D over S gives a 4-polytope with shape space S and these marked facets.

=== FIDELITY
Paper: the last sentence of Theorem G(a). The printed text is in `CORRESPONDENCE.md`.
Lean: `compact_exact`. `IsRegularFamily` and `IsRealized` are those of Challenge.lean (Definition 1.5, with models). `IsExactlyRealized` is the same with the shape space S itself and a homeomorphism Θ that is regular in both directions.
The module opens the library namespace PT4.Jp for four helper theorems; they are not statements of the paper. Clean: only the three standard axioms. No cited theorem.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `compact_exact` SAME as the last sentence of Theorem G(a). `Solution.lean` joins it to the equivalence before it, in `Theorem_G_a` of `Challenge.lean`; `IsRealizedWithoutModel` there is the same definition as `IsExactlyRealized` here.

=== STATEMENTS
`nF_reg` `ext_move_reg` `extReg` `compact_exact`
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Jl PT4.Fp PT4.Mf PT4.Jf PT4.Fdm

/-- the facet forms `nF` of a regular family are regular -/
theorem nF_reg {s : Type} {E H : Finset (MvPolynomial s ℚ)} (A : Type) [Finite A] (x : Basic E H → A → EV 5) (xr : ∀ v, CV {f | Reg E H f} fun y => x y v) (Z : Set A) (d : A) :
    CV {f | Reg E H f} fun y => PT4.Jc.nF (x y) Z d := fun a => by
  classical
  have : Fintype (Fin 4 → Z) := Fintype.ofFinite _
  have ar : ∀ (c : Fin 4 → Z) i, Reg E H fun y => (aF fun k => x y (c k)) i := fun c i => by
    show Reg E H (fun y => Matrix.det (fun i' j => (Fin.snoc (fun k => x y (c k)) (Pi.single i 1) : Fin 5 → EV 5) i' j : Matrix (Fin 5) (Fin 5) ℝ))
    refine PT4.Fa.Reg.det fun i' j => ?_
    refine Fin.lastCases ?_ (fun k => ?_) i'
    · simp only [Fin.snoc_last, Pi.single_apply]; split_ifs; exacts [PT4.Fa.Reg.one, PT4.Fa.Reg.zero]
    · simp only [Fin.snoc_castSucc]; exact xr _ j
  have e : (fun y => PT4.Jc.nF (x y) Z d a) = fun y => ∑ c : Fin 4 → Z, ((aF fun k => x y (c k)) ⬝ᵥ x y d) * (aF fun k => x y (c k)) a := by
    funext y; simp only [PT4.Jc.nF]; rw [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
  show Reg E H _
  rw [e]
  exact Reg.sum _ fun c => (PT4.Fa.Reg.dot (ar c) (xr d)).mul (ar c a)

/-- The unmarked vertices can be moved; the proof is that of the library theorem `ext_move`, for each class `G` that contains the forms `nF`. -/
theorem ext_move_reg {S : Type} [Nonempty S] {F : Set (S → ℝ)} (hF : FunCls F) {J : Type} {V : J → Type} {l : J → S → EV 5} {g : S → ∀ j, V j → EV 5} (X : ExtM F l g) :
    ∃ (I : Type) (_ : Fintype I) (h : I → S → ℝ) (δ : S → ℝ), (∀ i, h i ∈ F) ∧ δ ∈ F ∧ (∀ y, 0 < δ y) ∧ ∀ (T : Type) (θ : T → S) (G : Set (T → ℝ)), (∀ (A : Type) [Finite A] (x : T → A → EV 5), (∀ v, CV G fun t => x t v) → ∀ Z d, CV G fun t => PT4.Jc.nF (x t) Z d) → (∀ j v, CV G fun t => g (θ t) j v) → ∀ p : I → T → ℝ, (∀ i, p i ∈ G) → (∀ i t, |p i t - h i (θ t)| ≤ δ (θ t)) →
      ∃ l', ExtM G l' fun t => g (θ t) := by
  classical
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, q5⟩ := X
  let Mk : Set Φ := Set.range f
  have dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a, Z F a → Z F' a → F = F' := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ w h h'
    by_contra n
    exact q5 a b (fun q => n (q ▸ rfl)) w h h'
  have Pd : ∀ y, Pol (fun v => m y (nm Mk v)) (x y) := fun y => polar (P.pol y)
  have td : ∀ y a v, x y a ⬝ᵥ m y (nm Mk v) = 0 ↔ Zd Z Mk a v := fun y => ptab (P.tab y)
  have sep := psep dis
  obtain ⟨c, cr, D⟩ := dep_cls hF Pd td (fun v => P.lr _) P.xr
  let x1 : S → IX Z Mk → EV 5 := fun y => N3 (x y) (Zd Z Mk) (c y)
  let l1 : S → JX Z Mk → EV 5 := fun y => x3 (fun v => m y (nm Mk v)) (x y) (Zd Z Mk) (c y)
  have P1 : ∀ y, Pol (x1 y) (l1 y) := fun y => Pol.dual (trE_pol (Pd y) (td y) sep (D y))
  have t1 : ∀ y j v, l1 y j ⬝ᵥ x1 y v = 0 ↔ ZI Z Mk j v := fun y j v => by rw [dotProduct_comm]; exact (trE_tab (Pd y) (td y) (D y) v j).2
  have xr1 : ∀ v, CV F fun y => x1 y v := fun v => N3_cls hF P.xr cr v
  have low : ∀ y (u : IX Z Mk → EV 5), (∀ v, mkd Z Mk v → u v = x1 y v) → ∀ j, ∃ B : Submodule ℝ (EV 5), (∀ v, ZI Z Mk j v → u v ∈ B) ∧ finrank ℝ B ≤ 4 := fun y u hu j => by
    have old : ∀ a, (∃ F ∈ Mk, Z F a) → u (.inr (.inr a)) = x y a := fun a h => hu _ ⟨a, rfl, h⟩
    rcases j with G | p | g
    · obtain ⟨i, hi⟩ := (P.pol y).nz G.1
      refine ⟨_, fun v hv => ?_, ker1 hi.ne'⟩
      rcases v with q | q | a
      · exact hv.elim
      · exact hv.elim
      · rw [old a ⟨G.1, G.2, hv⟩]; exact (P.tab y _ _).2 hv
    · refine ⟨(LinearMap.ker (vd (m y p.1.2.1)) ⊓ LinearMap.ker (vd (m y p.1.1.1))) ⊔ Submodule.span ℝ {u (.inl p.1.1)}, fun v hv => ?_, ?_⟩
      · rcases v with q | q | a
        · obtain rfl : p.1.1 = q := hv
          exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        · exact hv.elim
        · have h1 : Z p.1.1.1 a := hv.1
          have h2 : Z p.1.2.1 a := hv.2
          rw [old a ⟨_, p.1.2.2, h2⟩]
          exact Submodule.mem_sup_left ⟨(P.tab y _ _).2 h2, (P.tab y _ _).2 h1⟩
      · have a1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.ker (vd (m y p.1.2.1)) ⊓ LinearMap.ker (vd (m y p.1.1.1))) (Submodule.span ℝ {u (.inl p.1.1)})
        have a2 := ker2 (P.pol y) (f := p.1.2.1) (g := p.1.1.1) fun h => p.1.1.2 (h ▸ p.1.2.2)
        have a3 := rk1 (u (.inl p.1.1))
        omega
    · have : Fintype {v // ZI Z Mk (.inr (.inr g)) v} := Fintype.ofFinite _
      refine ⟨Submodule.span ℝ (Set.range fun v : {v // ZI Z Mk (.inr (.inr g)) v} => u v.1), fun v hv => Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩, ?_⟩
      have k : Nat.card {v // ZI Z Mk (.inr (.inr g)) v} = 4 := trE_four g
      rw [Nat.card_eq_fintype_card] at k
      exact (finrank_range_le_card (R := ℝ) fun v : {v // ZI Z Mk (.inr (.inr g)) v} => u v.1).trans k.le
  obtain ⟨d, δ, δF, δ0, hδ⟩ := fam_near hF P1 t1 xr1 (mkd Z Mk) low
  refine ⟨IX Z Mk × Fin 5, inferInstance, fun i y => x1 y i.1 i.2, δ, fun i => xr1 i.1 i.2, δF, δ0, fun T θ G hE gr p pe hp => ?_⟩
  let x' : T → IX Z Mk → EV 5 := fun t v => if mkd Z Mk v then x1 (θ t) v else fun a => p (v, a) t
  have K := fun t => hδ (θ t) (x' t) (fun v hv => ite_eq_left hv) fun v a => by
    by_cases h : mkd Z Mk v
    · simp only [x', ite_eq_left h, sub_self, abs_zero]; exact (δ0 _).le
    · simp only [x', ite_eq_right h]; exact hp (v, a) t
  have old' : ∀ y j v, x' y (.inr (.inr (e j v))) = g (θ y) j v := fun y j v => by
    have h : mkd Z Mk (.inr (.inr (e j v))) := ⟨_, rfl, f j, ⟨j, rfl⟩, (q3 _ _).2 ⟨v, rfl⟩⟩
    simp only [x', ite_eq_left h]; exact q1 (θ y) j v
  have xr' : ∀ v, CV G fun y => x' y v := fun v => by
    by_cases h : mkd Z Mk v
    · obtain ⟨a, rfl, _, ⟨j, rfl⟩, ha⟩ := h
      obtain ⟨w, rfl⟩ := (q3 j a).1 ha
      simp only [old']; exact gr j w
    · simp only [x', ite_eq_right h]; exact fun a => pe (v, a)
  refine ⟨fun j y => nF (x' y) {v | ZI Z Mk (.inl ⟨f j, j, rfl⟩) v} (d (.inl ⟨f j, j, rfl⟩)), IX Z Mk, JX Z Mk, inferInstance, inferInstance, x', fun y j => nF (x' y) {v | ZI Z Mk j v} (d j), ZI Z Mk, fun j v => .inr (.inr (e j v)), fun j => .inl ⟨f j, j, rfl⟩,
    ⟨fun y => (K y).1, fun y => (K y).2, xr', fun j => hE _ x' xr' _ _⟩, old', fun y j => rfl, fun j w => ?_, fun j a b h => q4 j (Sum.inr.inj (Sum.inr.inj h)), fun i j n w h h' => ?_⟩
  · rcases w with q | q | a
    · exact iff_of_false (fun h => h.elim) (by simp)
    · exact iff_of_false (fun h => h.elim) (by simp)
    · refine (q3 j a).trans ⟨fun ⟨v, h⟩ => ⟨v, by rw [h]⟩, fun ⟨v, h⟩ => ⟨v, Sum.inr.inj (Sum.inr.inj h)⟩⟩
  · rcases w with q | q | a
    · exact h.elim
    · exact h.elim
    · exact q5 i j n a h h'


/-- A regular extension over `S` gives one polytope with the shape space `S`. -/
theorem extReg {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} (ne : (Basic E H).Nonempty) {J : Type} [Fintype J] (J2 : 2 ≤ Fintype.card J) {V : J → Type} [∀ j, Fintype (V j)] {L : ∀ j, Set (Set (V j))}
    {g : Basic E H → ∀ j, V j → EV 5} {l : J → Basic E H → EV 5} (K : ∀ y j, Fac3 (L j) (g y j)) (X : ExtM {f | Reg E H f} l g) :
    ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (Θ : PT4.G.Cls P ≃ₜ Basic E H), PU6.IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧
      (∀ j, PT4Fin.IsFacet P (Set.range (e j))) ∧ PT4.G.Biregular Θ.toEquiv ∧ ∀ w : PT4.G.Real P, JointM (g (Θ (PT4.G.cl w))) w.1 e := by
  classical
  obtain ⟨W, Φ, _, _, x, m, Z, i, f, P, q1, q2, q3, q4, q5⟩ := X
  have J1 : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let y00 : Basic E H := ⟨_, ne.some_mem⟩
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
  obtain ⟨U, _, Q, e, ei, r1, r2, r3, r4, r5⟩ := facetJoin s E H ne W Φ x m Z P.pol P.tab (fun w a => P.xr w a) (fun F a => P.lr F a) Mk (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ w h h'
    by_contra n
    exact q5 a b (fun q => n (q ▸ rfl)) w h h')
  let e0 : ∀ j, V j → U := fun j v => e ⟨i j v, mm j v⟩
  have ei0 : ∀ j, Function.Injective (e0 j) := fun j a b q => q4 j (congrArg Subtype.val (ei q))
  have e01 : ∀ a b, a ≠ b → ∀ v v', e0 a v ≠ e0 b v' := fun a b n v v' q => by
    have q : i a v = i b v' := congrArg Subtype.val (ei q)
    exact q5 a b n _ ((q3 a _).2 ⟨v, rfl⟩) ((q3 b _).2 ⟨v', q⟩)
  have r0 : ∀ j y, PU6.IsFace (Q y) (Set.range (e0 j)) := fun j y => by
    have := r4 (f j) ⟨j, rfl⟩ {a | Z (f j) a} (fun a h => h) (fun v hv => hv (f j) fun a h => h) y
    convert this using 1
    ext u; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, (q3 j _).2 ⟨v, rfl⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, h, rfl⟩; obtain ⟨v, rfl⟩ := (q3 j a).1 h; exact ⟨v, rfl⟩
  have n0 : ∀ j, Set.range (e0 j) ≠ Set.univ := fun j q => by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) j
    obtain ⟨v0⟩ := nV k
    obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q (e0 k v0); exact e01 _ _ hk.symm _ _ hv
  obtain ⟨Θ, t1, t2, t3⟩ := r5 y00
  have jo : ∀ w : PT4.G.Real (Q y00), JointM (g (Θ (PT4.G.cl w))) w.1 e0 := fun w => by
    obtain ⟨T, c, hc⟩ := t3 w
    exact ⟨T, fun j v => c ⟨i j v, mm j v⟩, fun j v => ⟨(hc _).1, by rw [(hc _).2, q1]⟩⟩
  refine ⟨U, inferInstance, Q y00, e0, Θ, r1 _, ei0, e01, fun j => ?_, t1, jo⟩
  obtain ⟨T, k, h1⟩ := jo ⟨Q y00, r1 y00, r2 y00 y00⟩
  exact jf_facet (K _ j) (h1 j) (r0 j _) (n0 j)

end PT4.Jp

open MarkedFacets.Challenge MarkedFacets.Solution

namespace MarkedFacets.Marked

/-- The family `F` is realized with the shape space `S` itself: one `4`-polytope `P` with shape space `S`, by a homeomorphism that is regular in both directions, has pairwise disjoint marked facets that are in the joint
position `F y` in the realizations of the class with the parameter `y`. -/
def IsExactlyRealized {ν J : Type} {V : J → Type} {S : Set (ν → ℝ)} (F : S → ∀ j, V j → Fin 5 → ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Fin 4 → ℝ) (e : ∀ j, V j → U) (Θ : ShapeSpace P ≃ₜ S),
    IsPolytope P ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') ∧ (∀ j, IsFacet P (Set.range (e j))) ∧ IsBiregular Θ ∧
    ∀ w : Realization P, ∃ (T : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (1, w.1 (e j v)) = k j v • F (Θ (classOf w)) j v

/-- **Over a compact basic set no model is needed.** Let `S` be a compact non-empty basic set and let `F` be a regular family of systems of at least two facets on `S`. If `F` is realized, then it is realized
with the shape space `S` itself. -/
theorem compact_exact (ν : Type) [Fintype ν] (S : Set (ν → ℝ)) (hS : IsBasic S) (ne : S.Nonempty) (co : IsCompact S) (J : Type) [Fintype J] (J2 : 2 ≤ Fintype.card J) (V : J → Type) [∀ j, Fintype (V j)]
    (L : ∀ j, Set (Set (V j))) (F : S → ∀ j, V j → Fin 5 → ℝ) (hF : IsRegularFamily L F) (R : IsRealized F) : IsExactlyRealized F := by
  obtain ⟨E, H, h⟩ := hS
  have h' : S = Basic E H := h
  subst h'
  have : Nonempty (Basic E H) := ne.to_subtype
  have cS : CompactSpace (Basic E H) := isCompact_iff_compactSpace.1 co
  have j0 : J := Classical.choice (Fintype.card_pos_iff.1 (by omega))
  have fam := family_of hF
  have R' := (PL4J.realized_iff ne fam).1 (Solution.realized_iff.1 R)
  obtain ⟨K, N⟩ := (PT4.JqE.exactC ν E H ne co J j0 V L F J2 fam.reg).1.1 R'
  obtain ⟨l, X⟩ := PT4.JqBd.extC_w PT4.JqE.weld (Basic E H) J j0 V L F J2 (fun j v i => PT4.Fp.Reg.cont (fam.reg j v i)) K N
  obtain ⟨I, _, h, δ, h1, h2, h3, h4⟩ := PT4.Jp.ext_move_reg (PT4.Jl.cont_cls _) X
  obtain ⟨y0, d0⟩ := (show Continuous δ from h2).exists_forall_le' (x₀ := Classical.arbitrary _) (by simp [Filter.cocompact_eq_bot])
  choose p hp using fun i => PT4.Jc.poly_near co (h1 i) (h3 y0)
  obtain ⟨l', X'⟩ := h4 _ id {f | PT4.Fp.Reg E H f} (fun A _ x => PT4.Jp.nF_reg A x) (fun j v a => fam.reg j v a) _ (fun i => PT4.Fp.Reg.poly (p i)) fun i t => (hp i t).le.trans (d0 t)
  exact PT4.Jp.extReg ne J2 K X'

end MarkedFacets.Marked
