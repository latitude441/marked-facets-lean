/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.OnlyIf
public import Library.MarkedFacesEveryDim.RealizedEnd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
One star step for a family of cones, and all star steps outside the marked faces. The star step is the cut `PT4.Fac.cut_pol'` with vertices and facets exchanged (`PT4.Jl.Pol.sw`).

`apex_edge`. Let v be another vertex of f, and r a vertex on all facets that contain u and v; suppose r is not u and not v. Take a facet f1 with v and without r. For M large z = M(x_v + x_u) - x_r is >= 0 at all facet forms: at a facet with u and v all three terms are 0; at the others x_v + x_u is > 0. So z = sum c_i x_i with c_i >= 0. The form of f is 0 at z, so c_i > 0 only for vertices i of f. The form of g is 0 at v, at r and at all vertices of f but u, so its value at z gives c_u = M. The form of f1 is 0 at v: M f1(u) - f1(r) = f1(z) >= c_u f1(u) = M f1(u). So f1(r) = 0, against the choice of f1.
`star_one`. If T lies on no facet now, only T is added to TT. Else let N be the facets that contain T; tau = the sum of T, p = the sum of all old vectors. Each facet form is > 0 at p, by (old). The form of f is 0 at tau exactly for f in N. Take c = 1 + the sum over f not in N of f(p)/f(tau), a regular function, and u = tau - p/c. Then f(u) < 0 for f in N and f(u) > 0 for the others. Each vertex w is on a facet that is not in N, because T has a name different from w. So for the exchanged family (vertices l, forms x, table Z f w read as "f is on w") u is a cut at the face N (`CutAt`), and `cut_pol'` gives: x together with u are the vertices of a cone, whose facets are the old facets f not in N (without u), and for each ridge between f in N and f' not in N one facet (f, f') with the vertices of f and f' in common, and u. All entries are regular. The state: (old), (nT) and (pos) are read off. (apx) u is an apex of (f, f'), with g = f'. Let v be a former new vertex. On f not in N let g be the facet of (apx). If g is not in N, take g. If g is in N, `out_edge` in the exchanged family gives f'' not in N next to g that contains the vertices of f but v; take (g, f''). On (f, f'): g for f contains T, since v is not old; so g is in N, and `out_edge` gives f'' not in N next to g that contains the vertices of f and f' in common but v; take (g, f''). (cl) Let B be in BB. T is not in B, so some facet f1 contains B and not T; so u is not on all facets with B. A vertex v on all new facets with B is on all old ones: a facet f in N with B has a neighbour f'' not in N with B (`out_edge` with f1), and v is on (f, f'').
`star_all`. Induction over the list.

=== STATEMENTS
S = `Basic E H` is any basic set, n any number. x_y (y in S) is a list of vectors of R^n, l_y the list of the facet forms of the cone over them, Z f w the table "the vector w is on the facet f"; the table does not depend on y; all entries are regular on S.
* `apex_edge`: let u be an APEX of the facet f: some facet g contains all vertices of f but u, and not u. Then u is joined by an edge to each other vertex of f.
* `StarF`: the state of the star steps. W0 = the names of the first family, xi its vectors, Z0 its table; e : W0 -> W the names in the present family. (old) the old names on a facet are on one facet of the first family; (nT) no set of TT lies on a facet; (apx) each vertex that is not old is an apex of each facet with it; (cl) each set of BB is the vertex set of a face; (pos) each vertex that is not old is (the sum of a set T of TT that lies on a facet of the first family) - eps (the sum of all old vectors).
* `star_one`: if T is a set of two or more old names that lies in no set of BB, there is a state with T added to TT. `star_all`: the same for a finite list of such sets T.

=== FIDELITY
The new vertex lies beyond the face, at tau - p/c. n and S are free; the two star theorems ask a point y0 of S. No published theorem is a hypothesis.
-/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Tou
open PT4.Dm PT4.Jq
open PT4.Fp (Reg)
open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv)
open PT4.Jl (Pol.sw tight)
open PT4.Fac (On Ed sepV Cl CutAt Sgn EW cm eZ cp cut_pol' e_tab out_edge)

/-- finitely many bounds in one -/
theorem big {Φ : Type} [Fintype Φ] (a b : Φ → ℝ) (ha : ∀ f, 0 ≤ a f) (hb : ∀ f, 0 ≤ b f) (h : ∀ f, a f = 0 → b f = 0) : ∃ M : ℝ, 0 < M ∧ ∀ f, b f ≤ M * a f := by
  have s0 := Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => div_nonneg (hb f) (ha f)
  refine ⟨1 + ∑ f, b f / a f, by linarith, fun f => ?_⟩
  by_cases k : a f = 0
  · rw [h f k, k, mul_zero]
  · have h1 : b f / a f ≤ 1 + ∑ f, b f / a f := by
      have := Finset.single_le_sum (fun f _ => div_nonneg (hb f) (ha f)) (Finset.mem_univ f); linarith
    calc b f = b f / a f * a f := (div_mul_cancel₀ _ k).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (ha f)

section one
variable {n : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop}

/-- u is an apex of the facet f: the other vertices of f lie on a facet without u -/
def Apx (Z : Φ → W → Prop) (u : W) (f : Φ) : Prop := ∃ g, (∀ w, Z f w → w ≠ u → Z g w) ∧ ¬ Z g u

/-- an apex of a facet is joined by an edge to each other vertex of this facet -/
theorem apex_edge (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) {u v : W} {f : Φ} (A : Apx Z u f) (hu : Z f u) (hv : Z f v) (n : v ≠ u) : Ed Z v u := by
  classical
  obtain ⟨g, g1, g2⟩ := A
  refine ⟨n, fun r hr => ?_⟩
  by_contra k; push Not at k
  obtain ⟨k1, k2⟩ := k
  have fr : Z f r := hr f hv hu
  obtain ⟨f1, a1, a2⟩ := sepV P tb k1
  have ad : ∀ f, l f ⬝ᵥ (x v + x u) = l f ⬝ᵥ x v + l f ⬝ᵥ x u := fun f => dotProduct_add _ _ _
  obtain ⟨M, M0, hM⟩ := big (fun f => l f ⬝ᵥ (x v + x u)) (fun f => l f ⬝ᵥ x r) (fun f => by rw [ad]; exact add_nonneg (P.nn _ _) (P.nn _ _)) (fun f => P.nn f r) fun f h => by
    rw [ad] at h
    have h1 := P.nn f v; have h2 := P.nn f u
    exact (tb _ _).2 (hr f ((tb _ _).1 (by linarith)) ((tb _ _).1 (by linarith)))
  have ev : ∀ f, l f ⬝ᵥ (M • (x v + x u) - x r) = M * (l f ⬝ᵥ x v + l f ⬝ᵥ x u) - l f ⬝ᵥ x r := fun f => by rw [dotProduct_sub, dotProduct_smul, ad, smul_eq_mul]
  obtain ⟨c, c0, hc⟩ := P.comp (M • (x v + x u) - x r) fun f => by rw [ev]; have := hM f; rw [ad] at this; linarith
  have cs : ∀ f, l f ⬝ᵥ (M • (x v + x u) - x r) = ∑ i, c i * (l f ⬝ᵥ x i) := fun f => by rw [hc, dotProduct_sum]; exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  have cf : ∀ i, c i ≠ 0 → Z f i := fun i hi => (tb f i).1 (tight P c0 hc (f := f) (by rw [ev, (tb _ _).2 hv, (tb _ _).2 hu, (tb _ _).2 fr]; ring) (lt_of_le_of_ne (c0 i) hi.symm))
  have gu : 0 < l g ⬝ᵥ x u := lt_of_le_of_ne (P.nn g u) fun q => g2 ((tb _ _).1 q.symm)
  have cu : c u = M := by
    have h1 := cs g
    rw [ev, (tb _ _).2 (g1 v hv n), (tb _ _).2 (g1 r fr k2), Finset.sum_eq_single u (fun i _ hi => by
      by_cases q : c i = 0
      · rw [q, zero_mul]
      · rw [(tb _ _).2 (g1 i (cf i q) hi), mul_zero]) (fun h => (h (Finset.mem_univ u)).elim)] at h1
    have h2 : (c u - M) * (l g ⬝ᵥ x u) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_right gu.ne']
  have h1 := cs f1
  rw [ev, (tb _ _).2 a1] at h1
  have h2 := Finset.single_le_sum (f := fun i => c i * (l f1 ⬝ᵥ x i)) (fun i _ => mul_nonneg (c0 i) (P.nn f1 i)) (Finset.mem_univ u)
  simp only [cu] at h2
  exact a2 ((tb _ _).1 (le_antisymm (by linarith) (P.nn _ _)))
end one

section fam
variable {s : Type} {E H : Finset (MvPolynomial s ℚ)} {n : ℕ} {W0 Φ0 : Type} [Fintype W0]

/-- THE STATE of the star steps: a family of cones with one table over S. The names W0 of the first family stay (e); the sets of TT lie on no facet; each other vertex is an apex of each facet with it and lies beyond the sum of a set of TT; the sets of BB are faces. -/
structure StarF (E H : Finset (MvPolynomial s ℚ)) (ξ : Basic E H → W0 → EV n) (Z0 : Φ0 → W0 → Prop) (BB : Set (Set W0)) (TT : Set (Finset W0)) {W Φ : Type} [Fintype W] [Fintype Φ] (x : Basic E H → W → EV n) (l : Basic E H → Φ → EV n) (Z : Φ → W → Prop) (e : W0 → W) : Prop where
  pol : ∀ y, Pol (x y) (l y)
  tab : ∀ y f w, l y f ⬝ᵥ x y w = 0 ↔ Z f w
  xr : ∀ w k, Reg E H fun y => x y w k
  lr : ∀ f k, Reg E H fun y => l y f k
  inj : Function.Injective e
  ex : ∀ y w, x y (e w) = ξ y w
  old : ∀ f, ∃ f0, ∀ w, Z f (e w) → Z0 f0 w
  nT : ∀ T ∈ TT, ∀ f, ∃ t ∈ T, ¬ Z f (e t)
  apx : ∀ u, (∀ w, u ≠ e w) → ∀ f, Z f u → Apx Z u f
  cl : ∀ B ∈ BB, Cl Z e B
  pos : ∀ u, (∀ w, u ≠ e w) → ∃ T ∈ TT, (∃ f0, ∀ t ∈ T, Z0 f0 t) ∧ ∀ y, ∃ ε : ℝ, x y u = ∑ t ∈ T, ξ y t - ε • ∑ w, ξ y w

variable {ξ : Basic E H → W0 → EV n} {Z0 : Φ0 → W0 → Prop} {BB : Set (Set W0)} {TT : Set (Finset W0)}

/-- **ONE STAR STEP** at the set T of old names: it is the cut `cut_pol'` with vertices and facets exchanged -/
theorem star_one (y0 : Basic E H) (n0 : ∀ f0, ∃ w, ¬ Z0 f0 w) {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E H → W → EV n} {l : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : W0 → W} (F : StarF E H ξ Z0 BB TT x l Z e)
    (T : Finset W0) (T2 : 2 ≤ T.card) (TB : ∀ B ∈ BB, ∃ t ∈ T, t ∉ B) :
    ∃ (W' Φ' : Type) (_ : Fintype W') (_ : Fintype Φ') (x' : Basic E H → W' → EV n) (l' : Basic E H → Φ' → EV n) (Z' : Φ' → W' → Prop) (e' : W0 → W'), StarF E H ξ Z0 BB (insert T TT) x' l' Z' e' := by
  classical
  by_cases hN : ∃ f, ∀ t ∈ T, Z f (e t)
  swap
  · push Not at hN
    exact ⟨W, Φ, _, _, x, l, Z, e, { F with
      nT := by
        rintro T' (rfl | h) f
        exacts [hN f, F.nT T' h f]
      pos := fun u hu => by obtain ⟨T', h, r⟩ := F.pos u hu; exact ⟨T', .inr h, r⟩ }⟩
  let Zs : W → Φ → Prop := fun w f => Z f w
  let A : Set W := {w | ∃ t ∈ T, w = e t}
  let N : Φ → Prop := fun f => ∀ t ∈ T, Z f (e t)
  let O : Φ → Prop := fun _ => False
  have onA : ∀ f, On Zs A f ↔ N f := fun f => ⟨fun h t ht => h (e t) ⟨t, ht, rfl⟩, by rintro h _ ⟨t, ht, rfl⟩; exact h t ht⟩
  let p : Basic E H → EV n := fun y => ∑ w, ξ y w
  let τ : Basic E H → EV n := fun y => ∑ t ∈ T, ξ y t
  have ξr : ∀ w k, Reg E H fun y => ξ y w k := fun w k => by simpa only [F.ex] using F.xr (e w) k
  have pr : ∀ k, Reg E H fun y => p y k := fun k => by simp only [p, Finset.sum_apply]; exact Reg.sum _ fun w => ξr w k
  have τr : ∀ k, Reg E H fun y => τ y k := fun k => by simp only [τ, Finset.sum_apply]; exact Reg.sum _ fun w => ξr w k
  have nn : ∀ y f w, 0 ≤ l y f ⬝ᵥ ξ y w := fun y f w => by rw [← F.ex]; exact (F.pol y).nn _ _
  have tb : ∀ y f w, l y f ⬝ᵥ ξ y w = 0 ↔ Z f (e w) := fun y f w => by rw [← F.ex]; exact F.tab _ _ _
  have lp : ∀ y f, 0 < l y f ⬝ᵥ p y := fun y f => by
    obtain ⟨f0, h0⟩ := F.old f
    obtain ⟨w, hw⟩ := n0 f0
    simp only [p]; rw [dotProduct_sum]
    exact Finset.sum_pos' (fun v _ => nn y f v) ⟨w, Finset.mem_univ w, lt_of_le_of_ne (nn y f w) fun q => hw (h0 w ((tb y f w).1 q.symm))⟩
  have lt : ∀ y f, 0 ≤ l y f ⬝ᵥ τ y ∧ (l y f ⬝ᵥ τ y = 0 ↔ N f) := fun y f => by
    simp only [τ]; rw [dotProduct_sum]
    exact ⟨Finset.sum_nonneg fun t _ => nn y f t, (Finset.sum_eq_zero_iff_of_nonneg fun t _ => nn y f t).trans ⟨fun h t ht => (tb y f t).1 (h t ht), fun h t ht => (tb y f t).2 (h t ht)⟩⟩
  -- the small number
  let q : Basic E H → Φ → ℝ := fun y f => if N f then 0 else (l y f ⬝ᵥ p y) / (l y f ⬝ᵥ τ y)
  have qr : ∀ f, Reg E H fun y => q y f := fun f => by
    by_cases k : N f
    · simp only [q, ite_eq_left k]; exact Reg.zero
    · simp only [q, ite_eq_right k]; exact Reg.div (Reg.dot (F.lr f) pr) (Reg.dot (F.lr f) τr) fun y k' => k ((lt y f).2.1 k')
  have q0 : ∀ y f, 0 ≤ q y f := fun y f => by simp only [q]; split_ifs; exacts [le_rfl, div_nonneg (lp y f).le (lt y f).1]
  let c : Basic E H → ℝ := fun y => 1 + ∑ f, q y f
  have cr : Reg E H c := Reg.one.add (Reg.sum _ qr)
  have c0 : ∀ y, 0 < c y := fun y => by have := Finset.sum_nonneg fun f (_ : f ∈ Finset.univ) => q0 y f; simp only [c]; linarith
  let u : Basic E H → EV n := fun y => τ y - (c y)⁻¹ • p y
  have ur : ∀ k, Reg E H fun y => u y k := fun k => (τr k).sub ((Reg.inv cr fun y => (c0 y).ne').mul (pr k))
  have ud : ∀ y f, u y ⬝ᵥ l y f = l y f ⬝ᵥ τ y - (c y)⁻¹ * (l y f ⬝ᵥ p y) := fun y f => by simp only [u]; rw [dotProduct_comm, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have p1 : ∀ y f, ¬ N f → 0 < u y ⬝ᵥ l y f := fun y f k => by
    have a0 : 0 < l y f ⬝ᵥ τ y := lt_of_le_of_ne (lt y f).1 fun k' => k ((lt y f).2.1 k'.symm)
    have : q y f < c y := by have := Finset.single_le_sum (fun f _ => q0 y f) (Finset.mem_univ f); simp only [c]; linarith
    simp only [q, ite_eq_right k] at this
    rw [div_lt_iff₀ a0] at this
    rw [ud, sub_pos, inv_mul_lt_iff₀ (c0 y)]; exact this
  have p2 : ∀ y f, N f → u y ⬝ᵥ l y f < 0 := fun y f k => by
    rw [ud, (lt y f).2.2 k, zero_sub, neg_neg_iff_pos]; exact mul_pos (inv_pos.2 (c0 y)) (lp y f)
  -- the cut
  have nf : ∀ w : W, ∃ f, Zs w f ∧ ¬ On Zs A f := fun w => by
    obtain ⟨t, ht, hne⟩ : ∃ t ∈ T, e t ≠ w := by
      by_contra k; push Not at k
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
      exact hab (F.inj ((k a ha).trans (k b hb).symm))
    obtain ⟨f, h1, h2⟩ := sepV (F.pol y0) (F.tab y0) hne
    exact ⟨f, h1, fun h => h2 ((onA f).1 h t ht)⟩
  have ts : ∀ y w f, x y w ⬝ᵥ l y f = 0 ↔ Zs w f := fun y w f => by rw [dotProduct_comm]; exact F.tab y f w
  have C : ∀ y, CutAt (l y) Zs A (u y) N O := fun y => ⟨⟨fun f => ⟨fun h => by by_contra k; exact (p1 y f k).not_gt h, p2 y f⟩, fun f => ⟨fun h => by
      by_cases k : N f
      exacts [(p2 y f k).ne h, (p1 y f k).ne' h], fun h => h.elim⟩⟩, fun f => (onA f).trans ⟨.inl, fun h => h.elim id fun h => h.elim⟩, hN, nf⟩
  have oe := fun {f f1 : Φ} (hf : N f) (h1 : ¬ N f1) (T' : Set W) (a : On Zs T' f) (b : On Zs T' f1) => out_edge (Pol.sw (F.pol y0)) (ts y0) (C y0) (q := f) (w := f1) hf (fun h => h1 ((onA f1).1 h)) T' a b
  have : Finite (EW Zs N O) := inferInstance
  have : Fintype (EW Zs N O) := Fintype.ofFinite _
  have et := fun y o φ => e_tab (Z := Zs) (Pol.sw (F.pol y)) (ts y) (C y).sg o φ
  -- a facet that contains the set B of BB and not T
  have fB : ∀ B ∈ BB, ∃ f1, ¬ N f1 ∧ ∀ b ∈ B, Z f1 (e b) := fun B hB => by
    obtain ⟨t, ht, tB⟩ := TB B hB
    by_contra k; push Not at k
    obtain ⟨b, hb, q⟩ := F.cl B hB (e t) fun f hf => by
      by_contra k'
      obtain ⟨b, hb, h⟩ := k f fun h => k' (h t ht)
      exact h (hf b hb)
    exact tB (F.inj q ▸ hb)
  refine ⟨Option W, EW Zs N O, inferInstance, inferInstance, fun y => cm (x y) (u y), fun y => PT4.Fac.ex (l y) Zs (u y) N O, fun φ o => eZ Zs N O o φ, fun w => some (e w), ?_⟩
  refine ⟨fun y => Pol.sw (cut_pol' (Pol.sw (F.pol y)) (ts y) (C y)), fun y φ o => by rw [dotProduct_comm]; exact (et y o φ).2, ?_, ?_, fun a b h => F.inj (Option.some_injective _ h), fun y w => F.ex y w, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | w) k
    exacts [ur k, F.xr w k]
  · rintro (f | r) k
    · exact F.lr _ _
    · exact ((Reg.dot ur (F.lr _)).mul (F.lr _ k)).sub ((Reg.dot ur (F.lr _)).mul (F.lr _ k))
  · rintro (f | r)
    · exact F.old f.1
    · obtain ⟨f0, h⟩ := F.old r.1.1; exact ⟨f0, fun w hw => h w hw.1⟩
  · rintro T' (rfl | h) (f | r)
    · have := f.2; simp only [N] at this; push Not at this; exact this
    · have := r.2.2.1.1; simp only [N] at this; push Not at this
      obtain ⟨t, h1, h2⟩ := this; exact ⟨t, h1, fun h => h2 h.2⟩
    · exact F.nT T' h f.1
    · obtain ⟨t, h1, h2⟩ := F.nT T' h r.1.1; exact ⟨t, h1, fun h => h2 h.1⟩
  · -- apex
    rintro (_ | v) hv (f | r) hf
    · exact (hf : False).elim
    · refine ⟨.inl ⟨r.1.2, r.2.2.1.1⟩, ?_, fun h => h⟩
      rintro (_ | w) h1 h2
      exacts [(h2 rfl).elim, h1.2]
    · have hv' : ∀ w, v ≠ e w := fun w q => hv w (congrArg some q)
      obtain ⟨g, g1, g2⟩ := F.apx v hv' f.1 hf
      by_cases k : N g
      · obtain ⟨f2, a1, a2⟩ := oe k f.2 {w | Z f.1 w ∧ w ≠ v} (fun w hw => g1 w hw.1 hw.2) fun w hw => hw.1
        refine ⟨.inr ⟨(g, f2), a2⟩, ?_, fun h => g2 h.1⟩
        rintro (_ | w) h1 h2
        · trivial
        · have wv : w ≠ v := fun q => h2 (congrArg some q)
          exact ⟨g1 w h1 wv, a1 w ⟨h1, wv⟩⟩
      · refine ⟨.inl ⟨g, k⟩, ?_, g2⟩
        rintro (_ | w) h1 h2
        exacts [h1, g1 w h1 fun q => h2 (congrArg some q)]
    · have hv' : ∀ w, v ≠ e w := fun w q => hv w (congrArg some q)
      obtain ⟨g, g1, g2⟩ := F.apx v hv' r.1.1 hf.1
      have k : N g := fun t ht => g1 _ (r.2.1 t ht) (hv' t).symm
      obtain ⟨f2, a1, a2⟩ := oe k r.2.2.1.1 {w | (Z r.1.1 w ∧ w ≠ v) ∧ Z r.1.2 w} (fun w hw => g1 w hw.1.1 hw.1.2) fun w hw => hw.2
      refine ⟨.inr ⟨(g, f2), a2⟩, ?_, fun h => g2 h.1⟩
      rintro (_ | w) h1 h2
      · trivial
      · have wv : w ≠ v := fun q => h2 (congrArg some q)
        exact ⟨g1 w h1.1 wv, a1 w ⟨⟨h1.1, wv⟩, h1.2⟩⟩
  · -- the marked faces stay
    intro B hB
    obtain ⟨f1, n1, h1⟩ := fB B hB
    rintro (_ | v) hv
    · exact (hv (.inl ⟨f1, n1⟩) h1 : False).elim
    · obtain ⟨b, hb, q⟩ := F.cl B hB v fun f hf => by
        by_cases k : N f
        · obtain ⟨f2, a1, a2⟩ := oe k n1 {w | ∃ b ∈ B, w = e b} (by rintro _ ⟨b, hb, rfl⟩; exact hf b hb) (by rintro _ ⟨b, hb, rfl⟩; exact h1 b hb)
          exact (hv (.inr ⟨(f, f2), a2⟩) fun b hb => ⟨hf b hb, a1 _ ⟨b, hb, rfl⟩⟩).1
        · exact hv (.inl ⟨f, k⟩) hf
      exact ⟨b, hb, congrArg some q⟩
  · rintro (_ | v) hv
    · obtain ⟨f, hf⟩ := hN
      obtain ⟨f0, h0⟩ := F.old f
      exact ⟨T, .inl rfl, ⟨f0, fun t ht => h0 t (hf t ht)⟩, fun y => ⟨(c y)⁻¹, rfl⟩⟩
    · obtain ⟨T', h, r⟩ := F.pos v fun w q => hv w (congrArg some q)
      exact ⟨T', .inr h, r⟩

/-- **ALL STAR STEPS** -/
theorem star_all (y0 : Basic E H) (n0 : ∀ f0, ∃ w, ¬ Z0 f0 w) (LT : Finset (Finset W0)) (hL : ∀ T ∈ LT, 2 ≤ T.card ∧ ∀ B ∈ BB, ∃ t ∈ T, t ∉ B)
    {W Φ : Type} [i1 : Fintype W] [i2 : Fintype Φ] {x : Basic E H → W → EV n} {l : Basic E H → Φ → EV n} {Z : Φ → W → Prop} {e : W0 → W} (F : StarF E H ξ Z0 BB ∅ x l Z e) :
    ∃ (W' Φ' : Type) (_ : Fintype W') (_ : Fintype Φ') (x' : Basic E H → W' → EV n) (l' : Basic E H → Φ' → EV n) (Z' : Φ' → W' → Prop) (e' : W0 → W'), StarF E H ξ Z0 BB (↑LT) x' l' Z' e' := by
  classical
  induction LT using Finset.induction_on with
  | empty => exact ⟨W, Φ, i1, i2, x, l, Z, e, by rw [Finset.coe_empty]; exact F⟩
  | insert T LT hT ih =>
    obtain ⟨W1, Φ1, j1, j2, x1, l1, Z1, e1, F1⟩ := ih fun T' h => hL T' (Finset.mem_insert_of_mem h)
    obtain ⟨h1, h2⟩ := hL T (Finset.mem_insert_self _ _)
    rw [Finset.coe_insert]
    exact star_one y0 n0 F1 T h1 h2
end fam

end PT4.Tou
