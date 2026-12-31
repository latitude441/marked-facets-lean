/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetsExact.SmallStars

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Steps 2 to 4 of the heights lemma: the start and one cut.
Let the star of j be the set of the cells that lie in an old cell with a ray of the marked cell j. (P) holds at all points of the star, so the stars of two marked cells meet only in 0. Start: f = mu_j on the marked cell j and f = 0 at the unmarked rays; mu_j < lam_i on the cell j for all i. Then f = 0 on the cells off the stars, and f < lam_j on the star of j. Cut i: l_i = lam_i at the unmarked rays and on the cell i, l_i = mu_j on the cell j, j not i. So l_i <= lam_i, and l_i = lam_i on each cell that has no ray of a marked cell j, j not i.
Classes of l_i - f: < 0 at the rays of the stars of K (there f = lam_j and l_i <= lam_i < lam_j); > 0 at the rays of the star of i (there l_i = lam_i and f < lam_i); 0 on the other marked cells; no condition elsewhere. Let B be a new cell and w a ray of B that is also in a cell B' of the star of j. Then w is a sum of rays of the old cell of B that are also rays of the old cell of B', so they are sure rays. By (a) of the cut lemma the new function is f on B for j in K, thus lam_j; for j = i it is l_i on B, and l_i = lam_i there, because the old cell of B has no ray of another marked cell (else w would be in two stars).
On the star of j, j not in K + i, the new function is at most max(f, l_i) + e abs(x) < lam_j for e below the margin (`marg`). Bends off the stars: l_i is linear there, so by (b) the new bend is at least (1 - t)/2 bend(f) - e bend(g) >= -(delta/4 + delta/4) bend(g) >= -delta bend(g'), because bend(g) <= 2 bend(g'). At a wall inside an old cell the bend is >= 0.

Notes on the statements. (1) f_0 is 0 at the unmarked rays; another choice is e2 g_0. (2) The bound of the bend is given in advance as delta; another choice is e_k <= c/4^(m+1). (3) "Near R_j" is expressed by a condition on names of rays, which does not depend on y.

=== STATEMENTS
* `Stg`: the invariants after the cuts of the set K.
* `start`: the stage of the empty set, for each delta > 0.
* `lfun`: the function l_i of the cut i.
* `stepK`: from the stage K with delta/4 to the stage K + i with delta.
* `Bs.pt`: (P) at each point of the star
* `Bs.dj`: the stars of two marked cells meet only in 0
-/

/-! # Marked facets exact: height step

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Finset Module Matrix PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jq PT4.Ca

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Ch

section

variable {S : Type} {F : Set (S → ℝ)} {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] {J : Type}

variable {v : S → W → EV n} {C : Finset (Finset W)} {c : J → Finset W} {g : S → Finset W → EV n} {lam μ : J → S → EV n}

/-- (P) at each point of the star -/
theorem Bs.pt (D : Bs F v C c g lam) {y : S} {A : Finset W} (hA : A ∈ C) {j : J} (hj : Tc c A j) {x : EV n} (hx : InS (v y) A x) (x0 : x ≠ 0) : 0 < lam j y ⬝ᵥ x ∧ ∀ i, i ≠ j → lam i y ⬝ᵥ x < lam j y ⬝ᵥ x := by
  refine ⟨pos_cone (fun w hw => (D.PP y A hA j hj w hw).1) hx x0, fun i ne => ?_⟩
  have := pos_cone (q := lam j y - lam i y) (fun w hw => by rw [sub_dotProduct]; exact sub_pos.2 ((D.PP y A hA j hj w hw).2 i ne)) hx x0
  rw [sub_dotProduct] at this; exact sub_pos.1 this

/-- the stars of two marked cells meet only in 0 -/
theorem Bs.dj (D : Bs F v C c g lam) {y : S} {A A' : Finset W} (hA : A ∈ C) (hA' : A' ∈ C) {j j' : J} (hj : Tc c A j) (hj' : Tc c A' j') {x : EV n} (hx : InS (v y) A x) (hx' : InS (v y) A' x) (x0 : x ≠ 0) : j = j' := by
  by_contra ne
  exact lt_asymm ((D.pt hA hj hx x0).2 j' (Ne.symm ne)) ((D.pt hA' hj' hx' x0).2 j ne)

theorem Bs.un (D : Bs F v C c g lam) {A : Finset W} (hA : A ∈ C) {j j' : J} (hj : Tc c A j) (hj' : Tc c A j') : j = j' := by
  obtain ⟨w, hw, h⟩ := hj; obtain ⟨w', hw', h'⟩ := hj'; exact (D.Q A hA).1 j j' w hw h w' hw' h'

theorem bend_nn {p : S → Finset W → EV n} (P : PLf F v C p) (G : SC v C p) {y : S} {A A' : Finset W} (h : Wl (v y) C A A') {w : W} (hw : w ∈ A') : 0 ≤ Jp (p y) A A' (v y w) := by
  by_cases k : w ∈ A
  · rw [Jp_eq]; exact (sub_eq_zero.2 (P.ag y A h.1 A' h.2.1 w k hw).symm).ge
  · exact (G y A A' h w hw k).le

/-- THE STAGE K of the induction: the marked cells j of K have the form lam_j on their whole star; on the others f = mu_j and f < lam_j on the star; the bend off the stars is at least -delta times the bend of g -/
structure Stg (F : Set (S → ℝ)) (v : S → W → EV n) (C : Finset (Finset W)) (c : J → Finset W) (g : S → Finset W → EV n) (lam μ : J → S → EV n) (K : Finset J) (δ : S → ℝ)
    {W' : Type} [Fintype W'] [DecidableEq W'] (v' : S → W' → EV n) (C' : Finset (Finset W')) (π : Finset W' → Finset W) (ι : W → W') (g' f : S → Finset W' → EV n) : Prop where
  T : TFan F v' C'
  R : Rf v C v' C' π
  Kp : Kp v c v' C' π ι
  Q : CSi v' C' fun j => (c j).image ι
  Pg : PLf F v' C' g'
  G : SC v' C' g'
  Pf : PLf F v' C' f
  gc : ∀ y j, g' y ((c j).image ι) = g y (c j)
  a : ∀ j ∈ K, ∀ B ∈ C', ∀ B' ∈ C', ∀ w ∈ B, w ∈ B' → Tc c (π B') j → ∀ y, f y B = lam j y
  b : ∀ j, j ∉ K → ∀ B ∈ C', Tc c (π B) j → ∀ y, ∀ w ∈ B, f y B ⬝ᵥ v' y w < lam j y ⬝ᵥ v' y w
  b' : ∀ j, j ∉ K → ∀ y, f y ((c j).image ι) = μ j y
  d : ∀ y A A', Wl (v' y) C' A A' → (∀ j, ¬ Tc c (π A) j) → (∀ j, ¬ Tc c (π A') j) → ∀ w ∈ A', -(δ y * Jp (g' y) A A' (v' y w)) ≤ Jp (f y) A A' (v' y w)
  e : ∀ y, ∀ B ∈ C', (∀ j, ¬ Tc c (π B) j) → ∀ w ∈ B, 0 ≤ f y B ⬝ᵥ v' y w

/-- THE START: f = mu_j on the marked cells, 0 at the unmarked rays -/
theorem start [Nonempty S] (hF : FunCls F) (D : Bs F v C c g lam) (μF : ∀ j, CV F (μ j)) (hμ : ∀ y j i, ∀ w ∈ c j, μ j y ⬝ᵥ v y w < lam i y ⬝ᵥ v y w) {δ : S → ℝ} (δ0 : ∀ y, 0 < δ y) : ∃ f, Stg F v C c g lam μ ∅ δ v C id id g f := by
  classical
  obtain ⟨f, Pf, f1, f2⟩ := interp hF D.T D.Q μ μF (fun _ _ => 0) fun _ _ _ _ => cls_zero hF
  have ic : (fun j => (c j).image id) = c := funext fun j => Finset.image_id
  have z : ∀ y, ∀ A ∈ C, (∀ j, ¬ Tc c A j) → f y A = 0 := fun y A hA h => D.T.ext y hA fun w hw => by
    rw [f2 y A hA w hw fun j hj => h j ⟨w, hw, hj⟩, zero_dotProduct]
  refine ⟨f, D.T, fun A hA => ⟨hA, fun y w hw => InS.ray hw⟩, ⟨fun _ _ _ _ => rfl, by rw [ic]; exact D.K, fun j => Finset.image_id⟩, by rw [ic]; exact D.Q, D.P, D.G, Pf, fun y j => by rw [Finset.image_id], fun j h => absurd h (Finset.notMem_empty _), fun j _ B hB hj y w hw => ?_, fun j _ y => ?_, fun y A A' h h1 h2 w hw => ?_, fun y B hB h w hw => ?_⟩
  · by_cases k : ∃ i, w ∈ c i
    · obtain ⟨i, hi⟩ := k; rw [f1 y B hB i w hw hi]; exact hμ y i j w hi
    · rw [f2 y B hB w hw fun i hi => k ⟨i, hi⟩]; exact (D.PP y B hB j hj w hw).1
  · rw [Finset.image_id]; exact D.T.ext y (D.K.1 j) fun w hw => f1 y _ (D.K.1 j) j w hw hw
  · rw [Jp_eq (f y), z y A h.1 h1, z y A' h.2.1 h2, sub_self]
    exact neg_nonpos.2 (mul_nonneg (δ0 y).le (bend_nn D.P D.G h hw))
  · rw [z y B hB h, zero_dotProduct]

/-- the function l_i of the cut i: lam_i at the unmarked rays and on the marked cell i, mu_j on the other marked cells -/
theorem lfun [Nonempty S] (hF : FunCls F) (D : Bs F v C c g lam) (μF : ∀ j, CV F (μ j)) (hμ : ∀ y j i, ∀ w ∈ c j, μ j y ⬝ᵥ v y w < lam i y ⬝ᵥ v y w) (i : J) :
    ∃ l, PLf F v C l ∧ (∀ y, ∀ A ∈ C, (∀ j, Tc c A j → j = i) → l y A = lam i y) ∧ (∀ y, ∀ A ∈ C, ∀ w ∈ A, l y A ⬝ᵥ v y w ≤ lam i y ⬝ᵥ v y w) ∧ ∀ y, ∀ j, j ≠ i → l y (c j) = μ j y := by
  classical
  obtain ⟨l, Pl, l1, l2⟩ := interp hF D.T D.Q (fun j => if j = i then lam i else μ j) (fun j => by split_ifs; exacts [D.lF i, μF j]) (fun w y => lam i y ⬝ᵥ v y w) fun A hA w hw => (D.lF i).dot hF (D.T.xF hA hw)
  refine ⟨l, Pl, fun y A hA h => D.T.ext y hA fun w hw => ?_, fun y A hA w hw => ?_, fun y j ne => D.T.ext y (D.K.1 j) fun w hw => ?_⟩
  · by_cases k : ∃ j, w ∈ c j
    · obtain ⟨j, hj⟩ := k; rw [l1 y A hA j w hw hj]; rw [ite_eq_left (h j ⟨w, hw, hj⟩)]
    · exact l2 y A hA w hw fun j hj => k ⟨j, hj⟩
  · by_cases k : ∃ j, w ∈ c j
    · obtain ⟨j, hj⟩ := k; rw [l1 y A hA j w hw hj]
      split_ifs
      · exact le_rfl
      · exact (hμ y j i w hj).le
    · exact (l2 y A hA w hw fun j hj => k ⟨j, hj⟩).le
  · rw [l1 y _ (D.K.1 j) j w hw hw]; rw [ite_eq_right ne]

/-- ONE CUT: from the stage K to the stage K + i -/
theorem stepK [Nonempty S] [Fintype J] [DecidableEq J] (CUT : CutLemma) (hF : FunCls F) (n0 : 0 < n) (D : Bs F v C c g lam) (μF : ∀ j, CV F (μ j)) (hμ : ∀ y j i, ∀ w ∈ c j, μ j y ⬝ᵥ v y w < lam i y ⬝ᵥ v y w)
    {K : Finset J} {i : J} (hi : i ∉ K) {δ : S → ℝ} (δF : δ ∈ F) (δ0 : ∀ y, 0 < δ y)
    {W1 : Type} [Fintype W1] [DecidableEq W1] {v1 : S → W1 → EV n} {C1 : Finset (Finset W1)} {π1 : Finset W1 → Finset W} {ι1 : W → W1} {g1 f1 : S → Finset W1 → EV n}
    (E : Stg F v C c g lam μ K (fun y => ((1 / 4 : ℚ) : ℝ) * δ y) v1 C1 π1 ι1 g1 f1) :
    ∃ (W2 : Type) (_ : Fintype W2) (_ : DecidableEq W2) (v2 : S → W2 → EV n) (C2 : Finset (Finset W2)) (π2 : Finset W2 → Finset W) (ι2 : W → W2) (g2 f2 : S → Finset W2 → EV n),
      Stg F v C c g lam μ (insert i K) δ v2 C2 π2 ι2 g2 f2 := by
  classical
  obtain ⟨y0⟩ := id ‹Nonempty S›
  obtain ⟨l, Pl, l1, l2, l3⟩ := lfun hF D μF hμ i
  have hπ : ∀ {B}, B ∈ C1 → π1 B ∈ C := fun h => (E.R _ h).1
  -- l at a point of an old cell
  have l2' : ∀ y, ∀ A ∈ C, ∀ x, InS (v y) A x → l y A ⬝ᵥ x ≤ lam i y ⬝ᵥ x := fun y A hA x hx => by
    have := hx.dot (q := lam i y - l y A) fun w hw => by rw [sub_dotProduct]; exact sub_nonneg.2 (l2 y A hA w hw)
    rw [sub_dotProduct] at this; exact sub_nonneg.1 this
  have li : ∀ y, ∀ A ∈ C, Tc c A i → l y A = lam i y := fun y A hA h => l1 y A hA fun j hj => D.un hA hj h
  -- the stars of the stage
  let St : W1 → J → Prop := fun w j => ∃ B ∈ C1, w ∈ B ∧ Tc c (π1 B) j
  have dj : ∀ {w j j'}, St w j → St w j' → j = j' := by
    rintro w j j' ⟨B, hB, hw, h⟩ ⟨B', hB', hw', h'⟩
    exact D.dj (y := y0) (hπ hB) (hπ hB') h h' ((E.R B hB).2 y0 w hw) ((E.R B' hB').2 y0 w hw') (ray_ne E.T y0 hB hw)
  have mk : ∀ {w j}, w ∈ (c j).image ι1 → St w j := fun {w j} h => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    exact ⟨_, E.Kp.2.1.1 j, h, by rw [E.Kp.2.2 j]; exact ⟨u, hu, hu⟩⟩
  -- the values of l - f
  have PL : PLf F v1 C1 fun y B => l y (π1 B) := E.R.res D.T Pl
  obtain ⟨φ, hφ⟩ := vl_of (PL.sub hF E.Pf)
  have vφ : ∀ y, ∀ B ∈ C1, ∀ w ∈ B, φ y w = l y (π1 B) ⬝ᵥ v1 y w - f1 y B ⬝ᵥ v1 y w := fun y B hB w hw => by
    rw [← hφ y B hB w hw, sub_dotProduct]
  have lt1 : ∀ y j, j ∈ K → ∀ B ∈ C1, Tc c (π1 B) j → ∀ x, InS (v y) (π1 B) x → x ≠ 0 → l y (π1 B) ⬝ᵥ x < lam j y ⬝ᵥ x := fun y j hj B hB h x hx x0 =>
    (l2' y _ (hπ hB) x hx).trans_lt ((D.pt (hπ hB) h hx x0).2 i fun q => hi (q ▸ hj))
  let τ : W1 → Cl := fun w => if ∃ j ∈ K, St w j then .neg else if St w i then .pos else if ∃ j, w ∈ (c j).image ι1 then .zero else .any
  have τn : ∀ {w j}, j ∈ K → St w j → τ w = .neg := fun {w j} h h' => ite_eq_left ⟨j, h, h'⟩
  have τp : ∀ {w}, St w i → τ w = .pos := fun {w} h => (ite_eq_right fun ⟨j, hj, h'⟩ => hi (dj h' h ▸ hj)).trans (ite_eq_left h)
  have τz : ∀ {w j}, w ∈ (c j).image ι1 → j ∉ K → j ≠ i → τ w = .zero := fun {w j} h h1 h2 =>
    (ite_eq_right fun ⟨j', hj, h'⟩ => h1 (dj h' (mk h) ▸ hj)).trans ((ite_eq_right fun q => h2 (dj (mk h) q)).trans (ite_eq_left ⟨j, h⟩))
  have τa : ∀ {w}, (¬ ∃ j ∈ K, St w j) → ¬ St w i → (¬ ∃ j, w ∈ (c j).image ι1) → τ w = .any := fun {w} h1 h2 h3 => (ite_eq_right h1).trans ((ite_eq_right h2).trans (ite_eq_right h3))
  have KL : Kl τ φ := kl_of fun w => by
    by_cases k1 : ∃ j ∈ K, St w j
    · obtain ⟨j, hj, h⟩ := k1
      rw [τn hj h]
      refine ⟨nofun, fun _ y => ?_, nofun⟩
      obtain ⟨B, hB, hw, h⟩ := h
      rw [vφ y B hB w hw, E.a j hj B hB B hB w hw hw h y]
      exact sub_neg.2 (lt1 y j hj B hB h _ ((E.R B hB).2 y w hw) (ray_ne E.T y hB hw))
    by_cases k2 : St w i
    · rw [τp k2]
      refine ⟨fun _ y => ?_, nofun, nofun⟩
      obtain ⟨B, hB, hw, h⟩ := k2
      rw [vφ y B hB w hw, li y _ (hπ hB) h]
      exact sub_pos.2 (E.b i hi B hB h y w hw)
    by_cases k3 : ∃ j, w ∈ (c j).image ι1
    · obtain ⟨j, hj⟩ := k3
      have j1 : j ∉ K := fun q => k1 ⟨j, q, mk hj⟩
      have j2 : j ≠ i := fun q => k2 (q ▸ mk hj)
      rw [τz hj j1 j2]
      refine ⟨nofun, nofun, fun _ y => ?_⟩
      rw [vφ y _ (E.Kp.2.1.1 j) w hj, E.b' j j1 y, E.Kp.2.2 j, l3 y j j2, sub_self]
    · rw [τa k1 k2 k3]; exact ⟨nofun, nofun, nofun⟩
  have MC : Mc τ fun j => (c j).image ι1 := fun j => by
    by_cases k1 : j ∈ K
    · exact Or.inr fun w hw => Or.inr (τn k1 (mk hw))
    by_cases k2 : j = i
    · subst k2; exact Or.inl fun w hw => Or.inr (τp (mk hw))
    · exact Or.inl fun w hw => Or.inl (τz hw k1 k2)
  -- the error
  let Pm : Finset W1 × J × Bool → Prop := fun k => k.1 ∈ C1 ∧ Tc c (π1 k.1) k.2.1 ∧ k.2.1 ∉ K ∧ k.2.1 ≠ i
  obtain ⟨e1, e1F, e10, he1⟩ := marg hF E.T Pm (fun k => k.1) (fun k y => lam k.2.1 y - if k.2.2 then f1 y k.1 else l y (π1 k.1)) (fun k h => h.1)
    (fun k h => CV.sub hF (D.lF _) (by cases k.2.2; exacts [PL.cv _ h.1, E.Pf.cv _ h.1])) fun k h y w hw => by
      obtain ⟨B, j, s⟩ := k
      obtain ⟨hB, h1, h2, h3⟩ := h
      dsimp only at hB h1 h2 h3 hw ⊢
      rw [sub_dotProduct]
      cases s
      · exact sub_pos.2 ((l2' y _ (hπ hB) _ ((E.R B hB).2 y w hw)).trans_lt ((D.pt (hπ hB) h1 ((E.R B hB).2 y w hw) (ray_ne E.T y hB hw)).2 i (Ne.symm h3)))
      · exact sub_pos.2 (E.b j h2 B hB h1 y w hw)
  obtain ⟨e, eF, e0, he⟩ := small_2 hF e1F (hF.mul _ (cq hF (1 / 4)) _ δF) e10 fun y => mul_pos (by norm_num) (δ0 y)
  obtain ⟨W2, _, _, v2, C2, π, ι, g2, h, T2, R2, K2, Q2, P2, G2, Ph, a1, -, a3, b1, b2, -, b4, c1, c2⟩ := CUT S F hF n W1 J v1 C1 (fun j => (c j).image ι1) f1 (fun y B => l y (π1 B)) g1 φ τ e E.T E.Kp.2.1 E.Q E.Pf PL E.Pg E.G hφ KL MC eF e0
  have im : (fun j => (c j).image (ι ∘ ι1)) = fun j => ((c j).image ι1).image ι := funext fun j => Finset.image_image.symm
  have imj : ∀ j, (c j).image (ι ∘ ι1) = ((c j).image ι1).image ι := fun j => Finset.image_image.symm
  have R := E.R.trans R2
  have hπ2 : ∀ {B}, B ∈ C2 → π B ∈ C1 := fun h => (R2 _ h).1
  -- a common ray of a cell and of a cell of the star
  have com : ∀ y, ∀ B ∈ C2, ∀ B' ∈ C2, ∀ w ∈ B, w ∈ B' → ∃ b : W1 → ℝ, (∀ u, 0 ≤ b u) ∧ (∀ u, b u ≠ 0 → u ∈ π B ∧ u ∈ π B') ∧ v2 y w = ∑ u, b u • v1 y u ∧ ∃ u, b u ≠ 0 := fun y B hB B' hB' w hw hw' => by
    obtain ⟨b, b0, bA, eb⟩ := E.T.ftf y _ (hπ2 hB) _ (hπ2 hB') _ ((R2 B hB).2 y w hw) ((R2 B' hB').2 y w hw')
    refine ⟨b, b0, fun u hu => Finset.mem_inter.1 (bA u hu), eb, ?_⟩
    by_contra q; push Not at q
    exact ray_ne T2 y hB hw (by rw [eb]; exact Finset.sum_eq_zero fun u _ => by rw [q u, zero_smul])
  refine ⟨W2, inferInstance, inferInstance, v2, C2, π1 ∘ π, ι ∘ ι1, g2, h, T2, R, E.Kp.trans K2, by rw [im]; exact Q2, P2, G2, Ph, fun y j => by rw [imj, a1, E.gc], ?_, ?_, ?_, ?_, ?_⟩
  · -- the stars of the finished cells and of the cell i
    intro j hj B hB B' hB' w hw hw' hT y
    obtain ⟨b, b0, bA, eb, u, hu⟩ := com y B hB B' hB' w hw hw'
    have hT : Tc c (π1 (π B')) j := hT
    have x0 := ray_ne T2 y hB hw
    have su : ∀ u, b u ≠ 0 → St u j := fun u hu => ⟨_, hπ2 hB', (bA u hu).2, hT⟩
    have i1 : InS (v y) (π1 (π B)) (v2 y w) := (R B hB).2 y w hw
    have i2 : InS (v y) (π1 (π B')) (v2 y w) := (R B' hB').2 y w hw'
    have el : l y (π1 (π B)) ⬝ᵥ v2 y w = l y (π1 (π B')) ⬝ᵥ v2 y w := Pl.agr D.T y (hπ (hπ2 hB)) (hπ (hπ2 hB')) i1 i2
    have ef : f1 y (π B) ⬝ᵥ v2 y w = f1 y (π B') ⬝ᵥ v2 y w := E.Pf.agr E.T y (hπ2 hB) (hπ2 hB') ((R2 B hB).2 y w hw) ((R2 B' hB').2 y w hw')
    by_cases k : j ∈ K
    · have := (b4 y B hB b b0 (fun u hu => ⟨(bA u hu).1, by rw [τn k (su u hu)]; simp⟩) (by rw [← eb]; exact InS.ray hw)).2
      rw [← eb] at this
      have f' : ∀ B ∈ C2, w ∈ B → f1 y (π B) = lam j y := fun B hB hw => by
        obtain ⟨b, b0, bA, eb, u, hu⟩ := com y B hB B' hB' w hw hw'
        exact E.a j k _ (hπ2 hB) _ (hπ2 hB') u (bA u hu).1 (bA u hu).2 hT y
      rw [this (by rw [el, f' B hB hw]; exact lt1 y j k _ (hπ2 hB') hT _ i2 x0), f' B hB hw]
    · have : j = i := (Finset.mem_insert.1 hj).resolve_right k
      subst this
      have := (b4 y B hB b b0 (fun u hu => ⟨(bA u hu).1, by rw [τp (su u hu)]; simp⟩) (by rw [← eb]; exact InS.ray hw)).1
      rw [← eb] at this
      rw [this (by
        rw [el, ef, li y _ (hπ (hπ2 hB')) hT]
        have := pos_cone (q := lam j y - f1 y (π B')) (fun u hu => by rw [sub_dotProduct]; exact sub_pos.2 (E.b j k _ (hπ2 hB') hT y u hu)) ((R2 B' hB').2 y w hw') x0
        rw [sub_dotProduct] at this; exact sub_pos.1 this)]
      exact l1 y _ (hπ (hπ2 hB)) fun j' hj' => D.dj (hπ (hπ2 hB)) (hπ (hπ2 hB')) hj' hT i1 i2 x0
  · -- the stars of the other cells
    intro j hj B hB hT y w hw
    have hT : Tc c (π1 (π B)) j := hT
    have j1 : j ∉ K := fun q => hj (Finset.mem_insert_of_mem q)
    have j2 : j ≠ i := fun q => hj (q ▸ Finset.mem_insert_self _ _)
    have x0 := ray_ne T2 y hB hw
    have m1 := he1 (π B, j, true) ⟨hπ2 hB, hT, j1, j2⟩ y _ ((R2 B hB).2 y w hw) x0
    have m2 := he1 (π B, j, false) ⟨hπ2 hB, hT, j1, j2⟩ y _ ((R2 B hB).2 y w hw) x0
    dsimp only at m1 m2
    rw [sub_dotProduct] at m1 m2
    simp only [ite_true] at m1
    simp only [Bool.false_eq_true, ite_false] at m2
    have m3 := (b1 y B hB _ (InS.ray hw)).2
    have m4 := mul_le_mul_of_nonneg_right (he y).1 (len_nn (v2 y w))
    rcases max_choice (f1 y (π B) ⬝ᵥ v2 y w) (l y (π1 (π B)) ⬝ᵥ v2 y w) with q | q <;> rw [q] at m3 <;> linarith
  · -- the other marked cells
    intro j hj y
    have j1 : j ∉ K := fun q => hj (Finset.mem_insert_of_mem q)
    have j2 : j ≠ i := fun q => hj (q ▸ Finset.mem_insert_self _ _)
    rw [imj]
    refine T2.ext y (K2.2.1.1 j) fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    have e1 : v2 y (ι u) = v1 y u := K2.1 j y u hu
    rw [e1]
    have := b2 y j u hu
    rw [this, E.b' j j1 y, E.Kp.2.2 j, l3 y j j2, max_self]
  · -- the bends off the stars
    intro y A A' hW h1 h2 w hw
    have g0 := bend_nn P2 G2 hW hw
    by_cases ne : π A = π A'
    · exact (neg_nonpos.2 (mul_nonneg (δ0 y).le g0)).trans (c2 y A A' hW ne w hw)
    · obtain ⟨t, t1, ht⟩ := c1 y A A' hW ne
      have hW1 := (R2.wall E.T hW ne).1
      have hx := (R2 A' hW.2.1).2 y w hw
      have u1 : -(((1 / 4 : ℚ) : ℝ) * δ y * Jp (g1 y) (π A) (π A') (v2 y w)) ≤ Jp (f1 y) (π A) (π A') (v2 y w) := by
        have := hx.dot (q := (f1 y (π A') - f1 y (π A)) + (((1 / 4 : ℚ) : ℝ) * δ y) • (g1 y (π A') - g1 y (π A))) fun u hu => by
          have := E.d y _ _ hW1 h1 h2 u hu
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; unfold Jp at this; linarith
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at this; unfold Jp; linarith
      have u2 : 0 ≤ Jp (g1 y) (π A) (π A') (v2 y w) := hx.dot fun u hu => bend_nn E.Pg E.G hW1 hu
      have u3 : Jp (fun B => l y (π1 B)) (π A) (π A') (v2 y w) = 0 := by
        rw [Jp_eq, l1 y _ (hπ (hπ2 hW.1)) fun j hj => absurd hj (h1 j), l1 y _ (hπ (hπ2 hW.2.1)) fun j hj => absurd hj (h2 j), sub_self]
      have u4 := ht w hw
      have u5 := a3 y A A' hW ne w hw
      have u6 := (he y).2
      rw [u3, mul_zero, add_zero] at u4
      obtain ⟨t2, t3⟩ := absle t1
      have d0 := δ0 y; have e0y := e0 y
      generalize Jp (g1 y) (π A) (π A') (v2 y w) = jg at *
      generalize Jp (f1 y) (π A) (π A') (v2 y w) = jf at *
      generalize Jp (h y) A A' (v2 y w) = jh at *
      generalize Jp (g2 y) A A' (v2 y w) = jg' at *
      push_cast at u1 u6
      have s1 := mul_le_mul_of_nonneg_left u1 (show 0 ≤ (1 - t) / 2 by linarith)
      have s2 := mul_nonneg (mul_nonneg d0.le u2) (show 0 ≤ (1 + t) / 2 by linarith)
      have s3 := mul_le_mul_of_nonneg_right u6 u2
      have s4 := mul_le_mul_of_nonneg_left u5 d0.le
      nlinarith
  · intro y B hB h1 w hw
    refine le_trans ?_ (le_trans (le_max_left _ _) (b1 y B hB _ (InS.ray hw)).1)
    exact ((R2 B hB).2 y w hw).dot fun u hu => E.e y _ (hπ2 hB) h1 u hu

end

end PT4.Ch
