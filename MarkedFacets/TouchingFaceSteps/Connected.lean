/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.TouchingFaceSteps.Definitions
public import MarkedFacets.TouchingFaceSteps.StarSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
After the star steps the unmarked vertices are connected, and each marked vertex has an unmarked neighbour.

`col`: if two old vertices are on the facet f, the set of all old vertices on f is not in TT (nT), so it is in a marked face. `mcol`: from `col`; if only one old vertex is on f and it is marked, some B_j contains it. `mp_end`: let f be one facet of the face and B_j the marked face of `mcol`; add to the facets of the face all facets that contain B_j; the vertices of B_j are exactly those on all of these facets (cl). `un_edge`: if one of the two is new, it is an apex, and `apex_edge` applies; if both are old, all old vertices on the facet are in one marked face, so both are marked.
`top_end`. Let p be the sum of all old vectors (1, vertex); it is inside, so f(p) > 0 for all facet forms f of the new cone and of the old one. For a point q put g_f(q) = f(1,q)/f(p), and let A(q) be the set of the facets f of the new cone where g_f(q) is smallest: the facets that the ray from p through (1,q) meets last. (near) The g_f are continuous and finitely many, so A(q') is in A(q) for q' near q. Let X be the boundary of Q_y0 without the marked faces.
(F2) For q in X some unmarked vertex lies on all facets of A(q). Else let t be the smallest value; z = (1,q) - t p is >= 0 at all facet forms and 0 exactly at those of A(q); so z is a sum with positive factors of vertices on all facets of A(q); these are marked, and by `mcol` they are in one marked face B_j. Let psi be a form that is 0 on B_j and > 0 at the other old vertices. psi(1,q) = t psi(p), psi(p) > 0 and psi(1,q) >= 0, so t >= 0. q is on an old facet: its form l has l(1,q) = 0, and 0 <= l(z) = - t l(p), so t <= 0. So t = 0 and (1,q) is in the cone of B_j, so q is in the marked face j, against q in X.
(F4) For each unmarked vertex u there is q in X so that u is on all facets of A(q). u is x_u = (the sum of T) - eps p, where T is one old vertex (u old, eps = 0) or the set of (pos); T is on an old facet and in no B_j. Let q be the mean of the vertices T: it is on an old facet, so in the boundary, and psi_j > 0 there for each j, so q is in X. Up to a positive factor g_f(q) is f(x_u)/f(p) + eps, and it is smallest where f(x_u) = 0.
Connected: let u be unmarked, C the set of the points q for which some unmarked vertex on all facets of A(q) is joined to u, C' the same with "not joined". Both are open by (near), and they cover X by (F2). If u' is not joined to u, both meet X by (F4). X is connected, so some q is in both; the two vertices are on one facet of A(q), so they are equal or joined by an edge (`un_edge`), a contradiction. One unmarked vertex: X is not empty, (F2). A neighbour of the marked vertex m: A(vertex m) consists of the facets with m; by (U2) and (near) there is q in X with A(q) in it; the vertex u of (F2) and m are on one facet of A(q), and `un_edge` applies.

=== STATEMENTS
Q_y are polytopes with the vertex names U, k : M -> U the marked vertices, B_j the marked faces; F is a state (`StarF`) over the family of the cones of Q_y in which TT is the set of ALL sets T of two or more vertices that lie in no marked face. e : U -> W are the old vertices, the others are new.
* `mcol`: the marked vertices on one facet are in one marked face. `mp_end`: the marked vertices on a face are the vertices of a face (`Mp`).
* `un_edge`: two vertices on one facet, one of them unmarked, are joined by an edge.
* `top_end`: if (U1) and (U2) hold for the polytope Q_y0 (`FreeT`), then the unmarked vertices are connected by edges between unmarked vertices, there is one, and each marked vertex has an unmarked neighbour.

=== FIDELITY
(U1), (U2) are asked at one point y0 only, for the polytope Q_y0 with which the star steps began. n = D + 2 >= 5 is used only to find a second vertex. No published theorem is a hypothesis.
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Tou
open PT4.Dm PT4.Jq
open PT4.Jl (Pol.sw tight)
open PT4.Fac (On Ed sepV Cl Mp US Nb mkd lst_of fac_big)
open PT4.Dma.C1 (ve)
open PT4.Coo (vf_ve)

section hull
variable {D : ℕ}

theorem ve_cont : Continuous (ve : (Fin (D + 1) → ℝ) → EV (D + 2)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · exact continuous_const
  · exact continuous_apply k

theorem ve_comb (q1 q2 : Fin (D + 1) → ℝ) {a b : ℝ} (h : a + b = 1) : (ve (a • q1 + b • q2) : EV (D + 2)) = a • ve q1 + b • ve q2 := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · show (1 : ℝ) = a * 1 + b * 1; linarith
  · rfl

/-- a form that is nonnegative on a set of points is nonnegative on the convex hull -/
theorem hull_ge {S : Set (Fin (D + 1) → ℝ)} (ψ : Dual ℝ (EV (D + 2))) (h : ∀ q ∈ S, 0 ≤ ψ (ve q)) {q : Fin (D + 1) → ℝ} (hq : q ∈ convexHull ℝ S) : 0 ≤ ψ (ve q) := by
  have c : Convex ℝ {q : Fin (D + 1) → ℝ | 0 ≤ ψ (ve q)} := by
    intro q1 h1 q2 h2 a b a0 b0 ab
    show 0 ≤ ψ (ve (a • q1 + b • q2))
    rw [ve_comb _ _ ab, map_add, map_smul, map_smul]
    exact add_nonneg (mul_nonneg a0 h1) (mul_nonneg b0 h2)
  exact convexHull_min (show S ⊆ {q : Fin (D + 1) → ℝ | 0 ≤ ψ (ve q)} from h) c hq

theorem hull_of {ι : Type} [Fintype ι] {v : ι → Fin (D + 1) → ℝ} {S : Set (Fin (D + 1) → ℝ)} {c : ι → ℝ} (c0 : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≠ 0 → v i ∈ S) {q : Fin (D + 1) → ℝ} (hq : (ve q : EV (D + 2)) = ∑ i, c i • ve (v i)) : q ∈ convexHull ℝ S := by
  classical
  have s1 : ∑ i, c i = 1 := by
    have h0 := congrFun hq 0
    rw [Finset.sum_apply] at h0
    have e : ∀ i, (c i • (ve (v i) : EV (D + 2))) 0 = c i := fun i => mul_one (c i)
    rw [Finset.sum_congr rfl fun i _ => e i] at h0; exact h0.symm
  have s2 : q = ∑ i, c i • v i := by
    funext k
    have h0 := congrFun hq k.succ
    rw [Finset.sum_apply] at h0 ⊢
    exact h0
  have f1 : ∑ i ∈ Finset.univ.filter (fun i => c i ≠ 0), c i = 1 := by rw [Finset.sum_filter_ne_zero]; exact s1
  have f2 : ∑ i ∈ Finset.univ.filter (fun i => c i ≠ 0), c i • v i = q := by
    rw [s2]; exact Finset.sum_filter_of_ne fun i _ hi k => hi (by rw [k, zero_smul])
  rw [← f2]
  exact (convex_convexHull ℝ S).sum_mem (fun i _ => c0 i) f1 fun i hi => subset_convexHull ℝ S (h i (Finset.mem_filter.1 hi).2)

variable {U Φ0 : Type} [Fintype U] [Fintype Φ0] {Q : U → Fin (D + 1) → ℝ} {l0 : Φ0 → EV (D + 2)}

theorem hull_form (P0 : Pol (fun u => ve (Q u)) l0) {q : Fin (D + 1) → ℝ} (hq : q ∈ convexHull ℝ (Set.range Q)) (f : Φ0) : 0 ≤ l0 f ⬝ᵥ ve q :=
  hull_ge (vd (l0 f)) (by rintro _ ⟨u, rfl⟩; exact P0.nn f u) hq

/-- a boundary point is on the hull and on one facet -/
theorem front_zero (P0 : Pol (fun u => ve (Q u)) l0) {q : Fin (D + 1) → ℝ} (hq : q ∈ frontier (convexHull ℝ (Set.range Q))) : q ∈ convexHull ℝ (Set.range Q) ∧ ∃ f, l0 f ⬝ᵥ ve q = 0 := by
  have cl : IsClosed (convexHull ℝ (Set.range Q)) := (Set.finite_range Q).isClosed_convexHull ℝ
  have h1 : q ∈ convexHull ℝ (Set.range Q) := cl.frontier_subset hq
  refine ⟨h1, ?_⟩
  by_contra k; push Not at k
  apply hq.2
  have op : IsOpen {q : Fin (D + 1) → ℝ | ∀ f, 0 < l0 f ⬝ᵥ (ve q : EV (D + 2))} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun f => isOpen_lt continuous_const (continuous_const.dotProduct ve_cont)
  refine mem_interior.2 ⟨_, fun q' hq' => ?_, op, fun f => lt_of_le_of_ne (hull_form P0 h1 f) (k f).symm⟩
  obtain ⟨c, c0, hc⟩ := P0.comp (ve q') fun f => (hq' f).le
  exact hull_of (v := Q) (S := Set.range Q) c0 (fun i _ => ⟨i, rfl⟩) hc

/-- a point of the hull on a facet is a boundary point -/
theorem zero_front (P0 : Pol (fun u => ve (Q u)) l0) {q : Fin (D + 1) → ℝ} (hq : q ∈ convexHull ℝ (Set.range Q)) {f : Φ0} (h : l0 f ⬝ᵥ ve q = 0) : q ∈ frontier (convexHull ℝ (Set.range Q)) := by
  refine ⟨subset_closure hq, fun hi => ?_⟩
  obtain ⟨u, hu⟩ := P0.nz f
  have ct : Continuous fun t : ℝ => (1 + t) • q + (-t) • Q u := by fun_prop
  have h0 : (fun t : ℝ => (1 + t) • q + (-t) • Q u) 0 ∈ interior (convexHull ℝ (Set.range Q)) := by simpa using hi
  have ev := ct.continuousAt.eventually (isOpen_interior.mem_nhds h0)
  obtain ⟨t, ht, t0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ))).exists
  have h2 := hull_form P0 (interior_subset ht) f
  rw [ve_comb _ _ (by ring), dotProduct_add, dotProduct_smul, dotProduct_smul, h, smul_zero, zero_add, smul_eq_mul] at h2
  have h3 := mul_pos (show (0 : ℝ) < t from t0) hu
  linarith
end hull

section main
variable {D : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {U Φ0 M J : Type} [Fintype U] [Fintype Φ0] {Q : Basic E H → U → Fin (D + 1) → ℝ} {l0 : Φ0 → EV (D + 2)} {Z0 : Φ0 → U → Prop} {B : J → Set M} {k : M → U} {TT : Set (Finset U)}
  {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E H → W → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → W → Prop} {e : U → W}

/-- the marked faces as sets of vertices -/
def BBt (B : J → Set M) (k : M → U) : Set (Set U) := Set.range fun j => k '' B j

/-- two old vertices on a facet: then all old vertices on it are in one marked face -/
theorem col (F : StarF E H (fun y u => ve (Q y u)) Z0 (BBt B k) TT x l Z e) (hT : ∀ T : Finset U, 2 ≤ T.card → (∀ j, ∃ t ∈ T, t ∉ k '' B j) → T ∈ TT) (φ : Φ) {a b : U} (ab : a ≠ b) (ha : Z φ (e a)) (hb : Z φ (e b)) : ∃ j, ∀ w, Z φ (e w) → w ∈ k '' B j := by
  classical
  by_contra h; push Not at h
  let T : Finset U := Finset.univ.filter fun w => Z φ (e w)
  have mT : ∀ w, w ∈ T ↔ Z φ (e w) := fun w => by simp [T]
  have T2 : 2 ≤ T.card := Finset.one_lt_card.2 ⟨a, (mT a).2 ha, b, (mT b).2 hb, ab⟩
  obtain ⟨t, t1, t2⟩ := F.nT T (hT T T2 fun j => by obtain ⟨w, w1, w2⟩ := h j; exact ⟨w, (mT w).2 w1, w2⟩) φ
  exact t2 ((mT t).1 t1)

/-- the marked vertices on a facet are in one marked face -/
theorem mcol [Nonempty J] (F : StarF E H (fun y u => ve (Q y u)) Z0 (BBt B k) TT x l Z e) (hT : ∀ T : Finset U, 2 ≤ T.card → (∀ j, ∃ t ∈ T, t ∉ k '' B j) → T ∈ TT) (cov : ∀ m, ∃ j, m ∈ B j) (φ : Φ) : ∃ j, ∀ m, Z φ (e (k m)) → k m ∈ k '' B j := by
  by_cases h : ∃ m, Z φ (e (k m))
  · obtain ⟨m, hm⟩ := h
    by_cases h2 : ∃ b, b ≠ k m ∧ Z φ (e b)
    · obtain ⟨b, b1, b2⟩ := h2
      obtain ⟨j, hj⟩ := col F hT φ b1 b2 hm
      exact ⟨j, fun m' h => hj _ h⟩
    · push Not at h2
      obtain ⟨j, hj⟩ := cov m
      refine ⟨j, fun m' h => ?_⟩
      by_cases q : k m' = k m
      · rw [q]; exact ⟨m, hj, rfl⟩
      · exact (h2 _ q h).elim
  · push Not at h
    exact ⟨Classical.arbitrary J, fun m hm => (h m hm).elim⟩

/-- the marked vertices of a face are a face -/
theorem mp_end [Nonempty J] (F : StarF E H (fun y u => ve (Q y u)) Z0 (BBt B k) TT x l Z e) (hT : ∀ T : Finset U, 2 ≤ T.card → (∀ j, ∃ t ∈ T, t ∉ k '' B j) → T ∈ TT) (cov : ∀ m, ∃ j, m ∈ B j) : Mp Z (mkd fun m => e (k m)) := by
  rintro Ψ ⟨φ, hφ⟩
  obtain ⟨j, hj⟩ := mcol F hT cov φ
  refine ⟨Ψ ∪ {f | ∀ b ∈ k '' B j, Z f (e b)}, fun v => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨b, ⟨m, -, rfl⟩, q⟩ := F.cl _ ⟨j, rfl⟩ v fun f hf => h f (.inr hf)
    exact ⟨⟨m, q.symm⟩, fun f hf => h f (.inl hf)⟩
  · rintro ⟨⟨m, rfl⟩, h⟩ f (hf | hf)
    · exact h f hf
    · exact hf _ (hj m (h φ hφ))

/-- two unmarked vertices on one facet are joined by an edge -/
theorem un_edge (y0 : Basic E H) (F : StarF E H (fun y u => ve (Q y u)) Z0 (BBt B k) TT x l Z e) (hT : ∀ T : Finset U, 2 ≤ T.card → (∀ j, ∃ t ∈ T, t ∉ k '' B j) → T ∈ TT) {u u' : W} (hu : ¬ mkd (fun m => e (k m)) u) {φ : Φ} (h : Z φ u) (h' : Z φ u') (n : u ≠ u') : Ed Z u u' := by
  by_cases a : ∃ w, u = e w
  · by_cases b : ∃ w, u' = e w
    · obtain ⟨w, rfl⟩ := a
      obtain ⟨w', rfl⟩ := b
      obtain ⟨j, hj⟩ := col F hT φ (fun q => n (congrArg e q)) h h'
      obtain ⟨m, -, q⟩ := hj w h
      exact (hu ⟨m, congrArg e q⟩).elim
    · push Not at b
      exact apex_edge (F.pol y0) (F.tab y0) (F.apx u' b φ h') h' h n
  · push Not at a
    exact (apex_edge (F.pol y0) (F.tab y0) (F.apx u a φ h) h h' n.symm).symm

/-- **THE TWO CONDITIONS IN TOPOLOGICAL WORDS GIVE THE CONDITIONS ON NAMES** after the star steps -/
theorem top_end [Nonempty J] (hD : 3 ≤ D) (y0 : Basic E H) (P0 : Pol (fun u => ve (Q y0 u)) l0) (tb0 : ∀ f u, l0 f ⬝ᵥ ve (Q y0 u) = 0 ↔ Z0 f u) (fac : ∀ j, PU6.IsFace (Q y0) (k '' B j)) (fr : FreeT (Q y0) B k)
    (F : StarF E H (fun y u => ve (Q y u)) Z0 (BBt B k) TT x l Z e) (hT : ∀ T : Finset U, 2 ≤ T.card → (∀ j, ∃ t ∈ T, t ∉ k '' B j) → T ∈ TT) (hT' : ∀ T ∈ TT, 2 ≤ T.card ∧ ∀ j, ∃ t ∈ T, t ∉ k '' B j) (cov : ∀ m, ∃ j, m ∈ B j) :
    (∀ u u', ¬ mkd (fun m => e (k m)) u → ¬ mkd (fun m => e (k m)) u' → Relation.ReflTransGen (US Z (mkd fun m => e (k m))) u u') ∧ (∃ q, ¬ mkd (fun m => e (k m)) q) ∧ ∀ m, Nb Z (mkd fun m => e (k m)) (e (k m)) := by
  classical
  obtain ⟨⟨Xne, Xpre⟩, Xcl⟩ := fr
  let ξ : U → EV (D + 2) := fun u => ve (Q y0 u)
  let p : EV (D + 2) := ∑ w, ξ w
  have ex : ∀ w, x y0 (e w) = ξ w := fun w => F.ex y0 w
  have nn : ∀ φ w, 0 ≤ l y0 φ ⬝ᵥ ξ w := fun φ w => by rw [← ex]; exact (F.pol y0).nn _ _
  have tb : ∀ φ w, l y0 φ ⬝ᵥ ξ w = 0 ↔ Z φ (e w) := fun φ w => by rw [← ex]; exact F.tab _ _ _
  have l0p : ∀ f, 0 < l0 f ⬝ᵥ p := fun f => by
    obtain ⟨w, hw⟩ := P0.nz f
    simp only [p]; rw [dotProduct_sum]; exact Finset.sum_pos' (fun v _ => P0.nn f v) ⟨w, Finset.mem_univ w, hw⟩
  have lp : ∀ φ, 0 < l y0 φ ⬝ᵥ p := fun φ => by
    obtain ⟨f0, h0⟩ := F.old φ
    obtain ⟨w, hw⟩ := P0.nz f0
    simp only [p]; rw [dotProduct_sum]
    exact Finset.sum_pos' (fun v _ => nn φ v) ⟨w, Finset.mem_univ w, lt_of_le_of_ne (nn φ w) fun q => hw.ne' ((tb0 f0 w).2 (h0 w ((tb φ w).1 q.symm)))⟩
  -- the forms of the marked faces
  have hψ : ∀ j, ∃ ψ : Dual ℝ (EV (D + 2)), (∀ w ∈ k '' B j, ψ (ξ w) = 0) ∧ ∀ w, w ∉ k '' B j → 0 < ψ (ξ w) := fun j => (vf_ve _ _).2 (fac j)
  choose ψ ψ0 ψ1 using hψ
  have ψn : ∀ j w, 0 ≤ ψ j (ξ w) := fun j w => by
    by_cases h : w ∈ k '' B j
    exacts [(ψ0 j w h).ge, (ψ1 j w h).le]
  have hullψ : ∀ j q, q ∈ convexHull ℝ (Q y0 '' (k '' B j)) → ψ j (ve q) = 0 := fun j q hq => by
    refine le_antisymm ?_ (hull_ge (ψ j) (by rintro _ ⟨w, hw, rfl⟩; exact (ψ0 j w hw).ge) hq)
    have := hull_ge (-ψ j) (by rintro _ ⟨w, hw, rfl⟩; show 0 ≤ -(ψ j (ξ w)); rw [ψ0 j w hw, neg_zero]) hq
    rw [LinearMap.neg_apply] at this; linarith
  have onF : ∀ u : W, ∃ φ, Z φ u := fun u => by
    obtain ⟨f, -⟩ := (show ∃ f, l y0 f ⬝ᵥ x y0 u ≠ 0 by
      by_contra h; push Not at h
      exact (lst_of (F.pol y0) (F.tab y0)).x0 u ((lst_of (F.pol y0) (F.tab y0)).pt _ h))
    obtain ⟨w, -, w2, -⟩ := fac_big (F.pol y0) (by omega) f u u
    obtain ⟨f', h, -⟩ := sepV (F.pol y0) (F.tab y0) w2
    exact ⟨f', h⟩
  -- the facets of the new cone seen from p at the point q
  let g : Φ → (Fin (D + 1) → ℝ) → ℝ := fun φ q => (l y0 φ ⬝ᵥ (ve q : EV (D + 2))) / (l y0 φ ⬝ᵥ p)
  have gc : ∀ φ, Continuous (g φ) := fun φ => (continuous_const.dotProduct ve_cont).div_const _
  let A : (Fin (D + 1) → ℝ) → Φ → Prop := fun q φ => ∀ φ', g φ q ≤ g φ' q
  have near : ∀ q, ∀ᶠ q' in nhds q, ∀ φ, A q' φ → A q φ := fun q => Filter.eventually_all.2 fun φ => by
    by_cases h : A q φ
    · exact Filter.Eventually.of_forall fun _ _ => h
    · simp only [A] at h; push Not at h
      obtain ⟨φ', h⟩ := h
      exact ((gc φ').continuousAt.eventually_lt (gc φ).continuousAt h).mono fun q' h' h2 => ((h2 φ').not_gt h').elim
  obtain ⟨X0, X0m⟩ := Xne
  have minF : ∀ q, ∃ φ, A q φ := fun q => by
    obtain ⟨-, f0, -⟩ := front_zero P0 X0m.1
    obtain ⟨w, -⟩ := P0.nz f0
    obtain ⟨φ1, -⟩ := onF (e w)
    have : Nonempty Φ := ⟨φ1⟩
    exact Finite.exists_min fun φ => g φ q
  -- each unmarked vertex is seen at a point outside the marked faces
  have F4 : ∀ u, ¬ mkd (fun m => e (k m)) u → ∃ q ∈ outT (Q y0) B k, ∀ φ, A q φ → Z φ u := fun u hu => by
    obtain ⟨T, Tn, f0, hf0, TB, ε, hx⟩ : ∃ T : Finset U, T.Nonempty ∧ ∃ f0, (∀ t ∈ T, Z0 f0 t) ∧ (∀ j, ∃ t ∈ T, t ∉ k '' B j) ∧ ∃ ε : ℝ, x y0 u = ∑ t ∈ T, ξ t - ε • p := by
      by_cases h : ∃ w, u = e w
      · obtain ⟨w, rfl⟩ := h
        obtain ⟨φ, hφ⟩ := onF (e w)
        obtain ⟨f0, h0⟩ := F.old φ
        exact ⟨{w}, Finset.singleton_nonempty w, f0, fun t ht => by rw [Finset.mem_singleton.1 ht]; exact h0 w hφ, fun j => ⟨w, Finset.mem_singleton_self w, by rintro ⟨m, -, q⟩; exact hu ⟨m, congrArg e q⟩⟩, 0, by rw [Finset.sum_singleton, zero_smul, sub_zero]; exact ex w⟩
      · push Not at h
        obtain ⟨T, hTT, ⟨f0, h0⟩, r⟩ := F.pos u h
        obtain ⟨T2, TB⟩ := hT' T hTT
        obtain ⟨ε, hε⟩ := r y0
        exact ⟨T, Finset.card_pos.1 (by omega), f0, h0, TB, ε, hε⟩
    have cT : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 Tn
    have ci := inv_pos.2 cT
    let q : Fin (D + 1) → ℝ := (T.card : ℝ)⁻¹ • ∑ t ∈ T, Q y0 t
    have vq : (ve q : EV (D + 2)) = (T.card : ℝ)⁻¹ • ∑ t ∈ T, ξ t := by
      funext i
      refine Fin.cases ?_ (fun a => ?_) i
      · show (1 : ℝ) = (T.card : ℝ)⁻¹ * (∑ t ∈ T, ξ t) 0
        rw [Finset.sum_apply, Finset.sum_congr rfl fun t _ => (show ξ t 0 = 1 from rfl), Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ cT.ne']
      · show (T.card : ℝ)⁻¹ * (∑ t ∈ T, Q y0 t) a = (T.card : ℝ)⁻¹ * (∑ t ∈ T, ξ t) a.succ
        rw [Finset.sum_apply, Finset.sum_apply]; rfl
    have qh : q ∈ convexHull ℝ (Set.range (Q y0)) := hull_of (c := fun t => if t ∈ T then (T.card : ℝ)⁻¹ else 0) (v := Q y0) (S := Set.range (Q y0)) (fun t => by split_ifs; exacts [ci.le, le_rfl]) (fun t _ => ⟨t, rfl⟩) (by
      rw [vq, Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => t ∈ T)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun t => ¬ t ∈ T) fun t ht => by rw [ite_eq_right (Finset.mem_filter.1 ht).2, zero_smul], add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun t ht => by rw [ite_eq_left ht])
    refine ⟨q, ⟨zero_front P0 qh (f := f0) ?_, fun hm => ?_⟩, fun φ hφ => ?_⟩
    · rw [vq, dotProduct_smul, dotProduct_sum, Finset.sum_eq_zero fun t ht => (tb0 f0 t).2 (hf0 t ht), smul_zero]
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hm
      have h1 := hullψ j q hj
      obtain ⟨t, t1, t2⟩ := TB j
      rw [vq, map_smul, map_sum, smul_eq_mul] at h1
      exact (mul_pos ci (Finset.sum_pos' (fun t _ => ψn j t) ⟨t, t1, ψ1 j t t2⟩)).ne' h1
    · obtain ⟨φ1, h1⟩ := onF u
      have val : ∀ φ, g φ q = (T.card : ℝ)⁻¹ * ((l y0 φ ⬝ᵥ x y0 u) / (l y0 φ ⬝ᵥ p) + ε) := fun φ => by
        have e1 : ∑ t ∈ T, ξ t = x y0 u + ε • p := by rw [hx, sub_add_cancel]
        show (l y0 φ ⬝ᵥ (ve q : EV (D + 2))) / _ = _
        rw [vq, e1, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have := (lp φ).ne'
        field_simp
      have h2 := hφ φ1
      rw [val, val, (F.tab y0 φ1 u).2 h1, zero_div, zero_add, mul_le_mul_iff_right₀ ci] at h2
      have h3 : (l y0 φ ⬝ᵥ x y0 u) / (l y0 φ ⬝ᵥ p) ≤ 0 := by linarith
      rw [div_le_iff₀ (lp φ), zero_mul] at h3
      exact (F.tab y0 φ u).1 (le_antisymm h3 ((F.pol y0).nn _ _))
  -- at each point outside the marked faces an unmarked vertex is seen
  have F2 : ∀ q ∈ outT (Q y0) B k, ∃ u, ¬ mkd (fun m => e (k m)) u ∧ ∀ φ, A q φ → Z φ u := fun q hq => by
    by_contra hno; push Not at hno
    obtain ⟨hq1, hq2⟩ := hq
    obtain ⟨qh, f0, qf⟩ := front_zero P0 hq1
    obtain ⟨φ0, h0⟩ := minF q
    obtain ⟨t, ht⟩ : ∃ t, t = g φ0 q := ⟨_, rfl⟩
    have lz : ∀ φ, l y0 φ ⬝ᵥ (ve q - t • p) = (g φ q - t) * (l y0 φ ⬝ᵥ p) := fun φ => by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_mul]; congr 1; exact (div_mul_cancel₀ _ (lp φ).ne').symm
    obtain ⟨c, c0, hc⟩ := (F.pol y0).comp (ve q - t • p) fun φ => by rw [lz, ht]; exact mul_nonneg (sub_nonneg.2 (h0 φ)) (lp φ).le
    have tg : ∀ i, c i ≠ 0 → ∀ φ, A q φ → Z φ i := fun i hi φ hφ => by
      have e1 : g φ q = t := by rw [ht]; exact le_antisymm (hφ φ0) (h0 φ)
      exact (F.tab y0 _ _).1 (tight (F.pol y0) c0 hc (f := φ) (by rw [lz, e1, sub_self, zero_mul]) (lt_of_le_of_ne (c0 i) hi.symm))
    have cm : ∀ i, c i ≠ 0 → ∃ m, e (k m) = i := fun i hi => by
      by_contra h
      obtain ⟨φ, a1, a2⟩ := hno i fun m hm => h ⟨m, hm⟩
      exact a2 (tg i hi φ a1)
    obtain ⟨j, hj⟩ := mcol F hT cov φ0
    have cj : ∀ w, c (e w) ≠ 0 → w ∈ k '' B j := fun w hw => by
      obtain ⟨m, hm⟩ := cm _ hw
      have z := tg _ hw φ0 h0
      rw [← F.inj hm] at z ⊢; exact hj m z
    have ez : (ve q : EV (D + 2)) - t • p = ∑ w, c (e w) • ξ w := by
      rw [hc]; symm
      refine Fintype.sum_of_injective e F.inj _ _ (fun i hi => ?_) fun w => by rw [ex]
      by_contra h
      obtain ⟨m, hm⟩ := cm i fun q => h (by rw [q, zero_smul])
      exact hi ⟨k m, hm⟩
    obtain ⟨w1, hw1⟩ : ∃ w, w ∉ k '' B j := by
      by_contra h; push Not at h
      apply hq2; refine Set.mem_iUnion.2 ⟨j, ?_⟩
      rw [show k '' B j = Set.univ from Set.eq_univ_iff_forall.2 h, Set.image_univ]; exact qh
    have ψp : 0 < ψ j p := by
      simp only [p]; rw [map_sum]; exact Finset.sum_pos' (fun w _ => ψn j w) ⟨w1, Finset.mem_univ w1, ψ1 j w1 hw1⟩
    have t1 : 0 ≤ t := by
      have a1 : ψ j (ve q) - t * ψ j p = 0 := by
        have h := congrArg (ψ j) ez
        rw [map_sub, map_smul, smul_eq_mul] at h
        rw [h, map_sum]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [map_smul, smul_eq_mul]
        by_cases h : c (e w) = 0
        · rw [h, zero_mul]
        · rw [ψ0 j w (cj w h), mul_zero]
      have a2 : 0 ≤ ψ j (ve q) := hull_ge (ψ j) (by rintro _ ⟨w, rfl⟩; exact ψn j w) qh
      by_contra h; push Not at h
      have := mul_neg_of_neg_of_pos h ψp
      linarith
    have t2 : t ≤ 0 := by
      have a1 : 0 ≤ l0 f0 ⬝ᵥ ((ve q : EV (D + 2)) - t • p) := by
        rw [ez, dotProduct_sum]; exact Finset.sum_nonneg fun w _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 _) (P0.nn f0 w)
      rw [dotProduct_sub, qf, dotProduct_smul, smul_eq_mul, zero_sub] at a1
      by_contra h; push Not at h
      have := mul_pos h (l0p f0)
      linarith
    rw [le_antisymm t2 t1, zero_smul, sub_zero] at ez
    exact hq2 (Set.mem_iUnion.2 ⟨j, hull_of (v := Q y0) (S := Q y0 '' (k '' B j)) (fun w => c0 (e w)) (fun w hw => ⟨w, cj w hw, rfl⟩) ez⟩)
  refine ⟨fun u u' hu hu' => ?_, ?_, fun m => ?_⟩
  · by_contra hn
    let C : Set (Fin (D + 1) → ℝ) := {q | ∃ v, ¬ mkd (fun m => e (k m)) v ∧ (∀ φ, A q φ → Z φ v) ∧ Relation.ReflTransGen (US Z (mkd fun m => e (k m))) u v}
    let C' : Set (Fin (D + 1) → ℝ) := {q | ∃ v, ¬ mkd (fun m => e (k m)) v ∧ (∀ φ, A q φ → Z φ v) ∧ ¬ Relation.ReflTransGen (US Z (mkd fun m => e (k m))) u v}
    have o1 : IsOpen C := isOpen_iff_mem_nhds.2 fun q ⟨v, v1, v2, v3⟩ => (near q).mono fun q' h => ⟨v, v1, fun φ hφ => v2 φ (h φ hφ), v3⟩
    have o2 : IsOpen C' := isOpen_iff_mem_nhds.2 fun q ⟨v, v1, v2, v3⟩ => (near q).mono fun q' h => ⟨v, v1, fun φ hφ => v2 φ (h φ hφ), v3⟩
    obtain ⟨q1, X1, h1⟩ := F4 u hu
    obtain ⟨q2, X2, h2⟩ := F4 u' hu'
    obtain ⟨q, -, ⟨v, v1, v2, v3⟩, ⟨v', w1, w2, w3⟩⟩ := Xpre C C' o1 o2 (fun q hq => by
      obtain ⟨v, v1, v2⟩ := F2 q hq
      by_cases r : Relation.ReflTransGen (US Z (mkd fun m => e (k m))) u v
      exacts [.inl ⟨v, v1, v2, r⟩, .inr ⟨v, v1, v2, r⟩]) ⟨q1, X1, u, hu, h1, .refl⟩ ⟨q2, X2, u', hu', h2, hn⟩
    obtain ⟨φ, hφ⟩ := minF q
    by_cases n : v = v'
    · exact w3 (n ▸ v3)
    · exact w3 (v3.tail ⟨v1, w1, un_edge y0 F hT v1 (v2 φ hφ) (w2 φ hφ) n⟩)
  · obtain ⟨u, hu, -⟩ := F2 X0 X0m
    exact ⟨u, hu⟩
  · have a0 : ∀ φ, A (Q y0 (k m)) φ → Z φ (e (k m)) := fun φ hφ => by
      obtain ⟨φ1, h1⟩ := onF (e (k m))
      have h2 : (l y0 φ ⬝ᵥ ξ (k m)) / (l y0 φ ⬝ᵥ p) ≤ (l y0 φ1 ⬝ᵥ ξ (k m)) / (l y0 φ1 ⬝ᵥ p) := hφ φ1
      rw [(tb φ1 (k m)).2 h1, zero_div, div_le_iff₀ (lp φ), zero_mul] at h2
      exact (tb φ (k m)).1 (le_antisymm h2 (nn _ _))
    obtain ⟨q, h1, h2⟩ := mem_closure_iff_nhds.1 (Xcl m) _ (near (Q y0 (k m)))
    obtain ⟨u, hu, h3⟩ := F2 q h2
    obtain ⟨φ, hφ⟩ := minF q
    exact ⟨u, hu, (un_edge y0 F hT hu (h3 φ hφ) (a0 φ (h1 φ hφ)) fun q => hu ⟨m, q.symm⟩).symm⟩
end main

end PT4.Tou
