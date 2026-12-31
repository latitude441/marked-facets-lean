/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesEveryDim.FirstSegmentGood

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The walk of points and frames together.
Each step is one segment. By `adj_li` the frame of the walking token stays independent; by `adj_off` it does not meet a resting token, because the heights are different; every flag is joined to psi through neighbour flags (`flag_conn`). The first segment is `fst_gf`. At the end all coordinates in the basis (a_0 - a_{D+1}, a_1 - a_0, .., a_D - a_0) of psi are constants.

Notes on the statements. The parameter space is any non-empty set S with a class G as in `KCls`; the signs do not depend on y.

=== STATEMENTS
* `WS`: a family x of vertex lists of polytopes of dimension D + 1 with one face lattice, scaled to sigma = 1, entries in the class, and pairwise different heights in (0,1).
* `walk_step`: one token goes to a neighbour flag, the others rest.
* `walk_all`: all tokens go to ONE flag psi, up to signs.
* `Ws`: the frames of all tokens
* `walk_one`: one token goes to any flag
-/

/-! # Marked faces every dim: joint walk

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Matrix unitInterval

set_option linter.unusedSectionVars false

set_option linter.deprecated false

namespace PT4.Dw

open PT4.Dm PT4.Dma.C1

open PT4.GConv (Vf rk face_rk_lt)

open PT4.Au (Fl Adj)

open PT4.Mx (CrnX)

open PT4.Jc (FunCls)

open PT4.Jl (CV cls_sub mem_congr cls_one cls_zero)

open PT4.Jk (KCls bc)

section walk

variable {D : ℕ} {S U J : Type} [Fintype U] {G : Set (I × S → ℝ)} {x : S → U → EV (D + 2)} {sg : S → EV (D + 2)} {s : J → ℝ}

theorem avg_cls {F : Set (S → ℝ)} (hF : FunCls F) (cx : ∀ u, CV F fun y => x y u) (Z : Set U) : CV F fun y => avg (x y) Z := by
  classical
  have h : CV F fun y => ∑ u, if u ∈ Z then x y u else 0 := CV.sum hF fun u => by
    by_cases h : u ∈ Z
    · simp only [h, if_true]; exact cx u
    · simp only [h, if_false]; exact fun _ => cls_zero hF
  have c : (fun _ : S => ((Z.ncard : ℝ))⁻¹) ∈ F := mem_congr (PT4.Ch.cq hF ((Z.ncard : ℚ)⁻¹)) fun _ => by push_cast; rfl
  intro i
  refine mem_congr (cv_smul hF c h i) fun y => ?_
  unfold avg; congr 1

/-- a family of polytopes with one face lattice, and heights -/
structure WS (G : Set (I × S → ℝ)) (x : S → U → EV (D + 2)) (sg : S → EV (D + 2)) (s : J → ℝ) : Prop where
  hG : KCls G
  hD : 3 ≤ D
  cx : ∀ u, CV (bc G) fun y => x y u
  h5 : ∀ y, rk (x y) Set.univ = D + 2
  h0 : ∀ y, Vf (x y) ∅
  hC : ∀ y y' Z, Vf (x y) Z ↔ Vf (x y') Z
  sg1 : ∀ y u, sg y ⬝ᵥ x y u = 1
  s0 : ∀ j, 0 < s j
  s1 : ∀ j, s j < 1
  sc : ∀ j, (fun _ : S => s j) ∈ bc G
  si : ∀ i j, i ≠ j → s i ≠ s j

/-- the frames of all tokens -/
noncomputable def Ws (x : S → U → EV (D + 2)) (s : J → ℝ) (κ : J → Fin D → ℝ) (fl : J → ℕ → Set U) (y : S) (j : J) : Fin (D + 1) → EV (D + 2) := st (mf (x y) (fl j)) (s j) (κ j)

def Sgn (κ : Fin D → ℝ) : Prop := ∀ k, κ k = 1 ∨ κ k = -1

theorem Sgn.ne {κ : Fin D → ℝ} (h : Sgn κ) (k : Fin D) : κ k ≠ 0 := by rcases h k with q | q <;> rw [q] <;> norm_num

theorem Sgn.flp {κ : Fin D → ℝ} (h : Sgn κ) (i : ℕ) : Sgn (flp i κ) := fun k => by
  unfold PT4.Dw.flp; split_ifs
  · rcases h k with q | q <;> rw [q] <;> simp
  · exact h k

theorem st_cls {F : Set (S → ℝ)} (hF : FunCls F) (cx : ∀ u, CV F fun y => x y u) (f : ℕ → Set U) {s : ℝ} (hs : (fun _ : S => s) ∈ F) {κ : Fin D → ℝ} (hκ : Sgn κ) (n : Fin (D + 1)) : CV F fun y => st (mf (x y) f) s κ n := by
  have cm : ∀ i, CV F fun y => mf (x y) f i := fun i => avg_cls hF cx _
  refine Fin.cases ?_ (fun k => ?_) n
  · exact cv_sub hF (cv_add hF (cv_smul hF (cls_sub hF (cls_one hF) hs) (cm 0)) (cv_smul hF hs (cm 2))) (cm _)
  · refine cv_smul hF (r := fun _ => κ k) ?_ (cv_sub hF (cm _) (cm _))
    rcases hκ k with q | q
    · exact mem_congr (cls_one hF) fun _ => q.symm
    · exact mem_congr (PT4.Ch.cq hF (-1)) fun _ => by rw [q]; norm_num

theorem st_sg {x : U → EV (D + 2)} {sg : EV (D + 2)} (h : ∀ u, sg ⬝ᵥ x u = 1) {f : ℕ → Set U} (ne : ∀ i, (f (i + 1)).Nonempty) (s : ℝ) (κ : Fin D → ℝ) (n : Fin (D + 1)) : sg ⬝ᵥ st (mf x f) s κ n = 0 := by
  have a : ∀ i, sg ⬝ᵥ mf x f i = 1 := fun i => avg_one h (ne i)
  refine Fin.cases ?_ (fun k => ?_) n
  · simp only [st, Fin.cons_zero, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, a]; ring
  · simp only [st, Fin.cons_succ, dotProduct_sub, dotProduct_smul, smul_eq_mul, a]; ring

theorem fl_ne {x : U → EV (D + 2)} (h5 : rk x Set.univ = D + 2) {f : ℕ → Set U} (F : Fl x (D + 2) f) (i : ℕ) : (f (i + 1)).Nonempty := by
  rcases Set.eq_empty_or_nonempty (f 1) with h | h
  · exact absurd (h ▸ Set.empty_subset _) (fl_not h5 F (i := 0) (j := 1) (by omega) (by omega))
  · exact h.mono (fl_mono F (by omega))

theorem WS.fl (W : WS G x sg s) {y y' : S} {f : ℕ → Set U} (F : Fl (x y) (D + 2) f) : Fl (x y') (D + 2) f := fl_tr (W.h5 y') (W.hC y y') F

theorem WS.adj (W : WS G x sg s) {y y' : S} {j : ℕ} {f f' : ℕ → Set U} (A : Adj (x y) (D + 2) j f f') : Adj (x y') (D + 2) j f f' := adj_tr (W.h5 y') (W.hC y y') A

variable [DecidableEq J]

/-- **ONE TOKEN GOES TO A NEIGHBOUR FLAG** -/
theorem walk_step (W : WS G x sg s) {y0 : S} {fl : J → ℕ → Set U} {κ : J → Fin D → ℝ} (F : ∀ j, Fl (x y0) (D + 2) (fl j)) (hκ : ∀ j, Sgn (κ j)) (j : J) {k : ℕ} {f' : ℕ → Set U} (A : Adj (x y0) (D + 2) k (fl j) f') :
    Jnd (dm := fun _ : J => D) G sg (Ws x s κ fl) (Ws x s (Function.update κ j (flp (k - 1) (κ j))) (Function.update fl j f')) := by
  have hB := W.hG.toHCls.bc
  have u1 : ∀ i, i ≠ j → Function.update fl j f' i = fl i := fun i h => Function.update_of_ne h _ _
  have u2 : ∀ i, i ≠ j → Function.update κ j (flp (k - 1) (κ j)) i = κ i := fun i h => Function.update_of_ne h _ _
  have F1 : ∀ i, Fl (x y0) (D + 2) (Function.update fl j f' i) := fun i => by
    by_cases h : i = j
    · subst h; rw [Function.update_self]; exact A.2.1
    · rw [u1 i h]; exact F i
  have hκ' : ∀ i, Sgn (Function.update κ j (flp (k - 1) (κ j)) i) := fun i => by
    by_cases h : i = j
    · subst h; rw [Function.update_self]; exact (hκ i).flp _
    · rw [u2 i h]; exact hκ i
  refine Jnd.seg W.hG (fun i n => st_cls hB W.cx _ (W.sc i) (hκ i) n) (fun i n => st_cls hB W.cx _ (W.sc i) (hκ' i) n) fun y t t0 t1 => ?_
  have h5 := W.h5 y
  have t1' : 0 ≤ 1 - t := by linarith
  let X : J → EV (D + 2) := fun i => (1 - t) • pt (x y) (s i) (fl i) + t • pt (x y) (s i) (Function.update fl j f' i)
  have Xr : ∀ i, i ≠ j → X i = pt (x y) (s i) (fl i) := fun i h => by simp only [X, u1 i h]; rw [← add_smul, sub_add_cancel, one_smul]
  have Xj : X j = (1 - t) • pt (x y) (s j) (fl j) + t • pt (x y) (s j) f' := by simp only [X, Function.update_self]
  have ptn : ∀ (n : EV (D + 2)), (∀ u, 0 ≤ n ⬝ᵥ x y u) → ∀ i f, 0 ≤ n ⬝ᵥ pt (x y) (s i) f := fun n hn i f => by
    rw [pt_dot]; exact add_nonneg (mul_nonneg (by have := W.s1 i; linarith) (avg_nn hn _)) (mul_nonneg (W.s0 i).le (avg_nn hn _))
  have PT4.Noc.Xt : ∀ (n : EV (D + 2)), (∀ u, 0 ≤ n ⬝ᵥ x y u) → ∀ i, 0 ≤ n ⬝ᵥ X i := fun n hn i => by
    simp only [X, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg t1' (ptn n hn _ _)) (mul_nonneg t0 (ptn n hn _ _))
  refine gf_of (q := avg (x y) Set.univ) (fun i n => ?_) (fun i => ?_) X (fun i => ?_) (fun i => ?_) fun i i' ii => ?_
  · show sg y ⬝ᵥ ((1 - t) • Ws x s κ fl y i n + t • Ws x s _ _ y i n) = 0
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, show sg y ⬝ᵥ Ws x s κ fl y i n = 0 from st_sg (W.sg1 y) (fl_ne h5 (W.fl (F i))) _ _ _, show sg y ⬝ᵥ Ws x s _ _ y i n = 0 from st_sg (W.sg1 y) (fl_ne h5 (W.fl (F1 i))) _ _ _, smul_zero, smul_zero, add_zero]
  · by_cases h : i = j
    · subst h
      have := adj_li W.hD (W.h0 y) h5 (W.adj (y' := y) A) (hκ i).ne (s i) t0 t1
      have e : (fun n : Fin (D + 1) => (1 - t) • Ws x s κ fl y i n + t • Ws x s (Function.update κ i (flp (k - 1) (κ i))) (Function.update fl i f') y i n) = fun n => (1 - t) • st (mf (x y) (fl i)) (s i) (κ i) n + t • st (mf (x y) f') (s i) (flp (k - 1) (κ i)) n := funext fun n => by
        simp only [Ws, Function.update_self]
      show LinearIndependent ℝ (fun n : Fin (D + 1) => (1 - t) • Ws x s κ fl y i n + t • Ws x s (Function.update κ i (flp (k - 1) (κ i))) (Function.update fl i f') y i n)
      rw [e]; exact this
    · have := st_li W.hD h5 (W.fl (y' := y) (F i)) (hκ i).ne (s i)
      have e : (fun n : Fin (D + 1) => (1 - t) • Ws x s κ fl y i n + t • Ws x s (Function.update κ j (flp (k - 1) (κ j))) (Function.update fl j f') y i n) = st (mf (x y) (fl i)) (s i) (κ i) := funext fun n => by
        simp only [Ws, u1 i h, u2 i h]; rw [← add_smul, sub_add_cancel, one_smul]
      show LinearIndependent ℝ (fun n : Fin (D + 1) => (1 - t) • Ws x s κ fl y i n + t • Ws x s (Function.update κ j (flp (k - 1) (κ j))) (Function.update fl j f') y i n)
      rw [e]; exact this
  · show (1 - t) • ((1 - s i) • mf (x y) (fl i) 0 + s i • mf (x y) (fl i) 2 - mf (x y) (fl i) (D + 1)) + t • ((1 - s i) • mf (x y) (Function.update fl j f' i) 0 + s i • mf (x y) (Function.update fl j f' i) 2 - mf (x y) (Function.update fl j f' i) (D + 1)) = X i - _
    rw [mf_top (W.fl (F i)), mf_top (W.fl (F1 i))]
    simp only [X, pt, smul_sub]
    have e : avg (x y) Set.univ = (1 - t) • avg (x y) Set.univ + t • avg (x y) Set.univ := by rw [← add_smul, sub_add_cancel, one_smul]
    nth_rw 3 [e]; abel
  · by_cases h : i = j
    · subst h
      obtain ⟨n, n1, n2, n3, n4⟩ := adj_bd W.hD h5 (W.adj (y' := y) A)
      refine ⟨n, ?_, n4, PT4.Noc.Xt n n1⟩
      rw [Xj, dotProduct_add, dotProduct_smul, dotProduct_smul, n2, n3, smul_zero, smul_zero, add_zero]
    · have Fi := W.fl (y' := y) (F i)
      obtain ⟨n, hn⟩ := fm_ex (Fi.vf (D + 1))
      have := W.hD
      refine ⟨n, ?_, hn.avp (by rw [← Fi.2 (D + 2) le_rfl]; exact fl_not h5 Fi (by omega) le_rfl), PT4.Noc.Xt n hn.nn⟩
      rw [Xr i h, pt_dot, show n ⬝ᵥ mf (x y) (fl i) 0 = 0 from hn.av0 (fl_mono Fi (by omega)), show n ⬝ᵥ mf (x y) (fl i) 2 = 0 from hn.av0 (fl_mono Fi (by omega))]; ring
  · by_cases h : i = j
    · subst h
      rw [Xj, Xr i' ii.symm]
      exact adj_off W.hD h5 (W.adj A) (W.fl (F i')) (W.s0 i) (W.s1 i) (W.s1 i') (W.si i i' ii) t0 t1
    · by_cases h' : i' = j
      · subst h'
        rw [Xj, Xr i h]
        exact (adj_off W.hD h5 (W.adj A) (W.fl (F i)) (W.s0 i') (W.s1 i') (W.s1 i) (W.si i' i ii.symm) t0 t1).symm
      · rw [Xr i h, Xr i' h']
        have := pt_off W.hD h5 (W.fl (F i)) (W.fl (F i)) ⟨1, le_rfl, by omega, rfl⟩ (W.fl (F i')) (W.s0 i) (W.s1 i) (W.s1 i') (W.si i i' ii) t0 t1
        rwa [← add_smul, sub_add_cancel, one_smul] at this

theorem ws_refl (W : WS G x sg s) {y0 : S} {fl : J → ℕ → Set U} {κ : J → Fin D → ℝ} (F : ∀ j, Fl (x y0) (D + 2) (fl j)) (hκ : ∀ j, Sgn (κ j)) : Jnd (dm := fun _ : J => D) G sg (Ws x s κ fl) (Ws x s κ fl) := by
  refine Jnd.refl (fun i n => st_cls W.hG.toHCls.bc W.cx _ (W.sc i) (hκ i) n) fun y => ?_
  have h5 := W.h5 y
  refine gf_of (q := avg (x y) Set.univ) (fun i n => st_sg (W.sg1 y) (fl_ne h5 (W.fl (F i))) _ _ _) (fun i => st_li W.hD h5 (W.fl (F i)) (hκ i).ne _) (fun i => pt (x y) (s i) (fl i)) (fun i => ?_) (fun i => ?_) fun i i' ii => ?_
  · show (1 - s i) • mf (x y) (fl i) 0 + s i • mf (x y) (fl i) 2 - mf (x y) (fl i) (D + 1) = _
    rw [mf_top (W.fl (F i))]; rfl
  · have Fi := W.fl (y' := y) (F i)
    obtain ⟨n, hn⟩ := fm_ex (Fi.vf (D + 1))
    have := W.hD
    refine ⟨n, ?_, hn.avp (by rw [← Fi.2 (D + 2) le_rfl]; exact fl_not h5 Fi (by omega) le_rfl), fun i => ?_⟩
    · rw [pt_dot, show n ⬝ᵥ mf (x y) (fl i) 0 = 0 from hn.av0 (fl_mono Fi (by omega)), show n ⬝ᵥ mf (x y) (fl i) 2 = 0 from hn.av0 (fl_mono Fi (by omega))]; ring
    · rw [pt_dot]; exact add_nonneg (mul_nonneg (by have := W.s1 i; linarith) (avg_nn hn.nn _)) (mul_nonneg (W.s0 i).le (avg_nn hn.nn _))
  · have := pt_off W.hD h5 (W.fl (F i)) (W.fl (F i)) ⟨1, le_rfl, by omega, rfl⟩ (W.fl (F i')) (W.s0 i) (W.s1 i) (W.s1 i') (W.si i i' ii) le_rfl zero_le_one
    simpa using this

/-- one token goes to any flag -/
theorem walk_one (W : WS G x sg s) {y0 : S} {fl : J → ℕ → Set U} {κ : J → Fin D → ℝ} (F : ∀ j, Fl (x y0) (D + 2) (fl j)) (hκ : ∀ j, Sgn (κ j)) (j : J) {ψ : ℕ → Set U} (Fψ : Fl (x y0) (D + 2) ψ) :
    ∃ κ' : Fin D → ℝ, Sgn κ' ∧ Jnd (dm := fun _ : J => D) G sg (Ws x s κ fl) (Ws x s (Function.update κ j κ') (Function.update fl j ψ)) := by
  refine PT4.Au.flag_conn (W.h0 y0) (W.h5 y0) (fun f => ∃ κ' : Fin D → ℝ, Sgn κ' ∧ Jnd (dm := fun _ : J => D) G sg (Ws x s κ fl) (Ws x s (Function.update κ j κ') (Function.update fl j f))) (D + 2) le_rfl (fun k f f' _ A h => ?_) (fl j) ψ (F j) Fψ (fun i hi => by rw [Fψ.2 i hi, (F j).2 i hi]) ⟨κ j, hκ j, ?_⟩
  · obtain ⟨κ', a, b⟩ := h
    have A' : Adj (x y0) (D + 2) k (Function.update fl j f j) f' := by rw [Function.update_self]; exact A
    have F1 : ∀ i, Fl (x y0) (D + 2) (Function.update fl j f i) := fun i => by
      by_cases h : i = j
      · subst h; rw [Function.update_self]; exact A.1
      · rw [Function.update_of_ne h]; exact F i
    have hκ' : ∀ i, Sgn (Function.update κ j κ' i) := fun i => by
      by_cases h : i = j
      · subst h; rw [Function.update_self]; exact a
      · rw [Function.update_of_ne h]; exact hκ i
    have := walk_step W F1 hκ' j A'
    rw [Function.update_idem, Function.update_idem, Function.update_self] at this
    exact ⟨_, a.flp _, b.trans W.hG this⟩
  · rw [Function.update_eq_self, Function.update_eq_self]; exact ws_refl W F hκ

/-- **ALL TOKENS GO TO ONE FLAG** -/
theorem walk_all [Fintype J] (W : WS G x sg s) {y0 : S} {fl : J → ℕ → Set U} {κ : J → Fin D → ℝ} (F : ∀ j, Fl (x y0) (D + 2) (fl j)) (hκ : ∀ j, Sgn (κ j)) {ψ : ℕ → Set U} (Fψ : Fl (x y0) (D + 2) ψ) :
    ∃ κ' : J → Fin D → ℝ, (∀ j, Sgn (κ' j)) ∧ Jnd (dm := fun _ : J => D) G sg (Ws x s κ fl) (Ws x s κ' fun _ => ψ) := by
  have key : ∀ T : Finset J, ∃ κ' : J → Fin D → ℝ, (∀ j, Sgn (κ' j)) ∧ Jnd (dm := fun _ : J => D) G sg (Ws x s κ fl) (Ws x s κ' fun j => if j ∈ T then ψ else fl j) := by
    intro T
    induction T using Finset.induction_on with
    | empty => refine ⟨κ, hκ, ?_⟩; simp only [Finset.notMem_empty, if_false]; exact ws_refl W F hκ
    | insert a T ha ih =>
      obtain ⟨κ', h1, h2⟩ := ih
      obtain ⟨κ'', h3, h4⟩ := walk_one W (fl := fun j => if j ∈ T then ψ else fl j) (fun j => by by_cases h : j ∈ T <;> simp only [h, if_true, if_false]; exacts [Fψ, F j]) h1 a Fψ
      refine ⟨Function.update κ' a κ'', fun j => ?_, ?_⟩
      · by_cases h : j = a
        · subst h; rw [Function.update_self]; exact h3
        · rw [Function.update_of_ne h]; exact h1 j
      · have e : (fun j => if j ∈ insert a T then ψ else fl j) = Function.update (fun j => if j ∈ T then ψ else fl j) a ψ := funext fun j => by
          by_cases h : j = a
          · subst h; rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
          · rw [Function.update_of_ne h]; simp only [Finset.mem_insert, h, false_or]
        rw [e]; exact h2.trans W.hG h4
  obtain ⟨κ', h1, h2⟩ := key Finset.univ
  simp only [Finset.mem_univ, if_true] at h2
  exact ⟨κ', h1, h2⟩

end walk

end PT4.Dw
