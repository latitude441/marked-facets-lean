/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.StepPolytope

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- COPY FOR THE SHORT PAPER. This file is the file of the same name in `Library/PrintedRing/` of the release marked-facets-lean v2.4, with one change: the numbers of the layout `lay` are those of Section 7 of the short paper, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20, in place of the numbers of the base host of the longer text with H = 9. The imports and the comments are changed to fit. Where the comment below names Theorem J, a step, or one of the Sections A.2, A.3 and A.10, it means the longer text; in the short paper the theorem is Theorem 2 and its proof is in Section 10. -/

/-!
# The polytope of the printed proof: the base host with an empty window

=== SOURCE
Section A.3 (the list of the base host) and Section A.10, "The polytope": the base host for S without columns for further functions, that is, with the index set ∅. The list of the vertex vectors consists of the sides of the two polygons and of the caps, and the valid cells are those at which no cap is negative.

=== HAND PROOF
The numbers of the layout are, for n̄ names, m̄ equations and c̄ = 3 n̄ + 7 m̄ caps of the arithmetic: the places P_i = 12 i + 3, the blocks P°_j = 12 n̄ + 24 j, N_1 = 48 n̄ + 96 m̄ + 196 + N, the centre rows 10, 30, 50, …, and M_1 = 20 c̄ + 20. There is no window. The proofs of the facts of the layout are the ones in `Library/Universal/Lay.lean` and `Library/LocalStructure/Helpers.lean`: the places are below N_1 and the columns of the caps are at most N_1 - 3 (`lay_ok`), the numbers of the columns of a solution satisfy the equations of the caps (`lay_val`), and columns that satisfy the conditions of the caps are the columns of a solution (`lay_solve`).

=== STATEMENTS
`lay` : the layout. `numbers` : its numbers are those of Section 7 of the short paper. `lay_ok`, `lay_val`, `lay_solve`, `lay_grid`, `lay_small`, `lay_input`, `rim_val` : its facts. `Xv`, `Cv` : the columns and the caps of the arithmetic of a point. **`PS`** : the polytope.
FIDELITY. The names, the columns, the frame caps, the chord caps and the square caps are those of Section A.3, which are also those of Section 7 of the short paper; the sizes N_1 and M_1 are those of Section 7. The window of Section A.3 is left out; it plays no part in the proof of Section A.10.
-/

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.LocSb PT4.GConv

set_option linter.unusedSectionVars false

namespace PT4.PrintedJ

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (N : ℕ)

/-- THE LAYOUT of the list of caps of Section 7 of the short paper, with its sizes -/
noncomputable def lay : Dat (Qc' I K R) R where
  N1 := N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100
  B := Fintype.card (Qc' I K R ⊕ R)
  S := Finset.univ.image (pl : Jc I K R → ℕ)
  o1 := o1 E
  o2 := o2 E
  o3 := o3 E
  o4 := o4
  e := fun r => (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5
  row := fun κ => ix κ

/-- THE NUMBERS of Section 7 of the short paper for n̄ = card I names and m̄ = card (K ⊕ R) equations: c̄ = 3 n̄ + 7 m̄ caps of the arithmetic, N_1 = 48 n̄ + 96 m̄ + 196 + N and M_1 = 20 c̄ + 20 -/
theorem numbers : ∃ c : ℕ, c = Fintype.card (Qc' I K R ⊕ R) ∧ c = 3 * Fintype.card I + 7 * Fintype.card (K ⊕ R) ∧
    (lay E N).N1 = 48 * Fintype.card I + 96 * Fintype.card (K ⊕ R) + 196 + N ∧ (lay E N).M1 = 20 * c + 20 := by
  have t : Fintype.card Th = 3 := rfl
  refine ⟨_, rfl, ?_, ?_, rfl⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, t]; omega
  · show N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 = _
    omega

theorem pl_mem (j : Jc I K R) : pl j ∈ (lay E N).S := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩

theorem mem_pl {p : ℕ} (h : p ∈ (lay E N).S) : ∃ j : Jc I K R, pl j = p := by
  obtain ⟨j, -, h⟩ := Finset.mem_image.1 h; exact ⟨j, h⟩

theorem pl_od (j : Jc I K R) : 4 ≤ pl j ∧ (pl j % 12 = 3 ∨ pl j % 12 = 7) ∧ pl j < (lay E N).N1 := by
  rcases j with ⟨i, b⟩ | ⟨t, s⟩
  · have := hp_lt' i
    have e : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
    cases b <;> simp only [pl] <;> unfold hp at * <;> omega
  · have := sl_lt (I := I) t s
    have e : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
    have a := off_bd t s
    simp only [pl]; unfold sl bk at *; omega

theorem cbE {m : ℤ} (h : 0 ≤ m) (h' : m ≤ (lay E N).N1) : Cb (lay E N).N1 (lay E N).S (2 * m) := Or.inl ⟨m.toNat, by omega, by omega⟩

theorem cbO (j : Jc I K R) : Cb (lay E N).N1 (lay E N).S (2 * (pl j : ℤ) + 1) := Or.inr ⟨pl j, pl_mem E N j, rfl⟩

theorem lay_ok (h : E.Ok) : (lay E N).Ok := by
  have en : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
  have cH : ∀ i : I, Cb (lay E N).N1 (lay E N).S (2 * (hp i : ℤ) + 1) := fun i => cbO E N (.inl (i, false))
  have cH4 : ∀ i : I, Cb (lay E N).N1 (lay E N).S (2 * ((hp i : ℤ) + 4) + 1) := fun i => by have := cbO E N (.inl (i, true)); simp only [pl] at this; push_cast at this; exact this
  have cS : ∀ (t : K ⊕ R) (s : Th), Cb (lay E N).N1 (lay E N).S (2 * (sl I t s : ℤ) + 1) := fun t s => cbO E N (.inr (t, s))
  have h15 : ∀ i : I, 15 ≤ hp i := fun i => by unfold hp; omega
  refine ⟨fun κ κ' q => ix_inj q, fun κ => ix_lt κ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨j, rfl⟩ := mem_pl E N hp; exact (pl_od E N j).2.2
  · intro p hp; obtain ⟨j, rfl⟩ := mem_pl E N hp; exact (pl_od E N j).2.1
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · have a := hp_lt' i; have a' := h15 i
      cases s <;> refine ⟨?_, cH4 i, ?_, ?_⟩ <;> first | exact cH i | exact cbE E N (by omega) (by omega)
    · have a := cm_bd E t s b; have a' := sl_lt (I := I) t s; have a'' := h15 (E.nt t s)
      exact ⟨cH _, cbE E N (by omega) (by omega), cbE E N (by omega) (by omega), cS t s⟩
    · have a := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x; have g := h.g01 k
      exact ⟨cS _ _, cbE E N (by omega) (by simp only [sl, PT4.Gf.off] at a; omega), cS _ _, cS _ _⟩
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · have a := hp_lt' i
      show 2 * ((hp i : ℤ) + 4) + 1 < _; omega
    · have a := cm_bd E t s b; have a' := sl_lt (I := I) t s; have a'' := h15 (E.nt t s)
      show 2 * (cm E t s b + (sl I t s - hp (E.nt t s))) < _; omega
    · have a := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x; have g := h.g01 k
      show 2 * ((bk I (Sum.inl k : K ⊕ R) : ℤ) + 31 + E.g k) < _
      simp only [sl, PT4.Gf.off] at a; omega
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · cases s <;> simp only [lay, o1, o2, o3, o4] <;> omega
    · have a := cm_bd E t s b
      simp only [lay, o1, o2, o3, o4]; omega
    · have g := h.g01 k
      simp only [lay, o1, o2, o3, o4, sl, PT4.Gf.off]; omega
  · intro r
    have a := sl_lt (I := I) (Sum.inr r : K ⊕ R) .x
    show 3 ≤ (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 ∧ (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 20 ≤ _
    simp only [sl, PT4.Gf.off] at a; omega
  · intro r d hd
    show ∃ p ∈ (lay E N).S, (p : ℤ) = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + d
    rcases hd with rfl | rfl | rfl
    · exact ⟨_, pl_mem E N (.inr (.inr r, .x)), by simp only [pl, sl, PT4.Gf.off]; push_cast; ring⟩
    · exact ⟨_, pl_mem E N (.inr (.inr r, .y)), by simp only [pl, sl, PT4.Gf.off]; push_cast; ring⟩
    · exact ⟨_, pl_mem E N (.inr (.inr r, .z)), by simp only [pl, sl, PT4.Gf.off]; push_cast; ring⟩
  · intro r p hp
    obtain ⟨j, rfl⟩ := mem_pl E N hp
    show (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 - 3 ≤ _ → _ ≤ (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 17 → _ = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 - 2 ∨ _ = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 2 ∨ _ = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 14
    intro q1 q2
    rcases j with ⟨i, b⟩ | ⟨t, s⟩
    · exfalso
      have := hp_lt i (Sum.inr r : K ⊕ R) .x
      cases b <;> simp only [pl, sl, PT4.Gf.off] at * <;> omega
    · have a := off_bd t s
      have : t = .inr r := by
        apply ix_inj
        simp only [pl, sl, bk] at q1 q2; omega
      subst this
      cases s <;> simp only [pl, sl, PT4.Gf.off] <;> omega

theorem lay_val (h : E.Ok) {v : I → ℝ} (hv : E.Sl v) (hn : E.Nr v) : (lay E N).Val (fv E v) := by
  have e1 : ∀ r, fv E v ((lay E N).e r + 2) = v (E.u r) := fun r => by
    refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .y); simp only [lay, sl, PT4.Gf.off]; push_cast; ring
  have e2 : ∀ r, fv E v ((lay E N).e r + 14) = v (E.w r) := fun r => by
    refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .z); simp only [lay, sl, PT4.Gf.off]; push_cast; ring
  have e3 : ∀ r, fv E v ((lay E N).e r - 2) = v (E.m r) := fun r => by
    refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .x); simp only [lay, sl, PT4.Gf.off]; push_cast; ring
  refine ⟨fv_fr E hv.bd, ?_, ?_, fun r => by rw [e1]; exact (hn r).1, fun r => by rw [e2]; exact (hn r).2, fun r => by rw [e1, e3]; exact h.um v hv.bd hv.ln r, fun r => by rw [e1, e2, e3]; exact hv.sq r⟩
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · cases s <;> simp only [lay, o1, o2, o3, o4] <;> simp only [vl_even, vl_odd, fv_h, fv_h4] <;> push_cast <;> ring
    · simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_h, fv_s]; push_cast; ring
    · have := hv.ln k
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_s, ES.nt]; simp only [sl, PT4.Gf.off]; push_cast; linarith
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · have := hv.bd i
      cases s <;> simp only [lay, o1, o2, o3, o4] <;> simp only [vl_even, vl_odd, fv_h, fv_h4] <;> push_cast <;> linarith
    · have := hv.bd (E.nt t s)
      have a : (sl I t s : ℝ) - hp (E.nt t s) + 3 ≤ 3 * (cm E t s b - hp (E.nt t s)) := by exact_mod_cast (cm_bd E t s b).2.2
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_h, fv_s]; push_cast; linarith
    · have a1 := hv.bd (E.a k); have a2 := hv.bd (E.b k); have a3 := hv.bd (E.c k)
      have g : (0 : ℝ) ≤ E.g k := by rcases h.g01 k with q | q <;> rw [q] <;> norm_num
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_s, ES.nt]; simp only [sl, PT4.Gf.off]; push_cast; linarith

theorem lay_solve (h : E.Ok) {A : ℤ → ℝ × ℝ} (P : PC (lay E N) A) : ∃ v : I → ℝ, E.Sl v ∧ ∀ p ∈ (lay E N).S, A (2 * (p : ℤ) + 1) = pt (p + fv E v p) := by
  have O := lay_ok E N h
  have en : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
  have h15 : ∀ i : I, 15 ≤ hp i := fun i => by unfold hp; omega
  have H : ∀ i : I, ∃ x : ℝ, A (2 * (hp i : ℤ) + 1) = pt (hp i + x) ∧ A (2 * ((hp i : ℤ) + 4) + 1) = pt (hp i + 4 + x) := by
    intro i
    have b1 := hp_lt' i; have b2 := h15 i
    have a1 := P.crs (.inl (i, .x)); have a2 := P.crs (.inl (i, .y)); have a3 := P.crs (.inl (i, .z))
    simp only [lay, o1, o2, o3, o4] at a1 a2 a3
    rw [P.evz _ (by omega) (by omega), P.evz _ (by omega) (by omega)] at a1 a2 a3
    simp only [pt] at a1 a2 a3
    push_cast at a1 a2 a3
    obtain ⟨r1, r2, r3⟩ := home (P := (hp i : ℝ)) (u := (A (2 * (hp i : ℤ) + 1)).1) (v := (A (2 * (hp i : ℤ) + 1)).2) (u' := (A (2 * ((hp i : ℤ) + 4) + 1)).1) (v' := (A (2 * ((hp i : ℤ) + 4) + 1)).2)
      (by linear_combination a1) (by linear_combination a2) (by linear_combination a3)
    refine ⟨(A (2 * (hp i : ℤ) + 1)).1 - hp i, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simp only [pt]; ring
    · simp only [pt]; rw [r3]; ring
    · simp only [pt]; rw [r1]; ring
    · simp only [pt]; rw [r2]; ring
  choose v h1 h4 using H
  have bd : ∀ i, 0 < v i ∧ v i < 1 := fun i => P.rng O (pl_mem E N (.inl (i, false))) (by have := h15 i; simp only [pl]; omega) (h1 i)
  have cp : ∀ t s, A (2 * (sl I t s : ℤ) + 1) = pt (sl I t s + v (E.nt t s)) := by
    intro t s
    have b1 := hp_lt (E.nt t s) t s; have b2 := h15 (E.nt t s); have b3 := sl_lt (I := I) t s
    have k := bd (E.nt t s)
    have c1 := cm_bd E t s false; have c2 := cm_bd E t s true
    have a1 := P.crs (.inr (.inl (t, s, false))); have a2 := P.crs (.inr (.inl (t, s, true)))
    have cc : cm E t s true = cm E t s false + 1 := by unfold cm; simp
    simp only [lay, o1, o2, o3, o4] at a1 a2
    rw [P.evz _ (by omega) (by omega), P.evz _ (by omega) (by omega), h1] at a1 a2
    rw [cc] at a2
    simp only [pt] at a1 a2
    push_cast at a1 a2
    have m2 : (hp (E.nt t s) : ℝ) + 2 ≤ cm E t s false := by exact_mod_cast c1.1
    have D0 : (hp (E.nt t s) : ℝ) + 24 ≤ sl I t s := by exact_mod_cast b1
    obtain ⟨r1, r2⟩ := copy (u := (hp (E.nt t s) : ℝ) + v (E.nt t s)) (U := (A (2 * (sl I t s : ℤ) + 1)).1) (V := (A (2 * (sl I t s : ℤ) + 1)).2) (i := (cm E t s false : ℝ)) (D := (sl I t s : ℝ) - hp (E.nt t s))
      (by linear_combination a1) (by linear_combination a2) (by intro q; linarith) (by intro q; linarith)
    exact Prod.ext (by rw [r1]; simp only [pt]; ring) (by rw [r2]; simp only [pt]; ring)
  have ln : ∀ k, v (E.a k) + v (E.b k) = v (E.c k) + E.g k := by
    intro k
    have a := P.crs (.inr (.inr k))
    have g := h.g01 k
    have b3 := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x
    simp only [lay, o1, o2, o3, o4] at a
    rw [cp, cp, cp, P.evz _ (by omega) (by simp only [sl, PT4.Gf.off] at b3; omega)] at a
    simp only [pt, sl, PT4.Gf.off, ES.nt] at a
    push_cast at a
    have a1 := bd (E.a k); have a2 := bd (E.b k); have a3 := bd (E.c k)
    have g0 : (0 : ℝ) ≤ E.g k := by rcases g with q | q <;> rw [q] <;> norm_num
    have key : (28 + (E.g k : ℝ) - v (E.c k)) * (4 + v (E.b k) - v (E.a k)) * (v (E.a k) + v (E.b k) - v (E.c k) - E.g k) = 0 := by linear_combination a
    have := (mul_eq_zero.1 key).resolve_left (mul_pos (by linarith) (by linarith)).ne'
    linarith
  refine ⟨v, ⟨bd, ln, fun r => ?_⟩, ?_⟩
  · have x1 := cp (.inr r) .x; have x2 := cp (.inr r) .y; have x3 := cp (.inr r) .z
    have k := bd (E.w r)
    have q := P.sq r (v (E.u r)) (v (E.m r)) (v (E.w r))
      (by have e : 2 * (lay E N).e r + 5 = 2 * (sl I (Sum.inr r : K ⊕ R) .y : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x2]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring)
      (by have e : 2 * (lay E N).e r + -3 = 2 * (sl I (Sum.inr r : K ⊕ R) .x : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x1]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring)
      (by have e : 2 * (lay E N).e r + 29 = 2 * (sl I (Sum.inr r : K ⊕ R) .z : ℤ) + 1 := by simp only [lay, sl, PT4.Gf.off]; push_cast; ring
          rw [e, x3]; simp only [lay, sl, PT4.Gf.off, ES.nt]; congr 1; push_cast; ring) (by linarith)
    have um := h.um v bd ln r
    have s : v (E.u r) + v (E.m r) = 2 / 3 := by linarith
    rw [s] at q
    linarith
  · intro p hp
    obtain ⟨j, rfl⟩ := mem_pl E N hp
    rw [fv_pl]
    rcases j with ⟨i, b⟩ | ⟨t, s⟩
    · cases b
      · exact h1 i
      · have := h4 i
        simp only [pl, ES.nm]; push_cast; exact this
    · exact cp t s

/-- THE LAYOUT IS AN INPUT OF THE ENGINE, for each family Y of points that lists all solutions of the system -/
theorem lay_input (h : E.Ok) {Y : Type} (val : Y → I → ℝ) (hv : ∀ y, E.Sl (val y)) (hn : ∀ y, E.Nr (val y)) (inj : Function.Injective val) (all : ∀ v, E.Sl v → ∃ y, val y = v) :
    PT4.Eng.Input (lay E N).N1 (lay E N).M1 (lay E N).S.card (fun y => XS (lay E N).S (fv E (val y))) (fun y => (lay E N).C (fv E (val y))) := by
  have O := lay_ok E N h
  have V := fun y => lay_val E N h (hv y) (hn y)
  refine PT4.Eng.input_code (Hh := (lay E N).H) (Rr := (lay E N).Rm) (fun p hp => ?_) O.sod (fun y => fv_fr E (hv y).bd) (fun y => Dat.sys O (V y)) (fun y => Dat.code O (V y)) (Dat.far O) (fun y y' q => ?_) (fun y a pa ha hc => ?_)
  · obtain ⟨j, rfl⟩ := mem_pl E N hp; exact ⟨(pl_od E N j).1, (pl_od E N j).2.2⟩
  · apply inj
    funext i
    have := q _ (pl_mem E N (.inl (i, false)))
    simp only [fv_pl] at this; exact this
  · obtain ⟨A, PA, fin⟩ := planar O (V y) a pa ha hc
    obtain ⟨v, sv, k⟩ := lay_solve E N h PA
    obtain ⟨y', rfl⟩ := all v sv
    exact ⟨y', fin _ (fv_fr E sv.bd) k⟩

end

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

/-- the columns and the caps of a point -/
noncomputable abbrev Xv (E : ES I K R) (N : ℕ) (v : I → ℝ) : Finset ℝ := XS (lay E N).S (fv E v)

/-- the caps of the arithmetic of a point -/
noncomputable abbrev Cv (E : ES I K R) (N : ℕ) (v : I → ℝ) : Qc' I K R ⊕ R → Ell := (lay E N).C (fv E v)

variable {E : ES I K R} (N : ℕ)

theorem lay_e (v : I → ℝ) (r : R) : fv E v ((lay E N).e r + 2) = v (E.u r) ∧ fv E v ((lay E N).e r + 14) = v (E.w r) ∧ fv E v ((lay E N).e r - 2) = v (E.m r) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .y); simp only [lay, sl, PT4.Gf.off]; push_cast; ring
  · refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .z); simp only [lay, sl, PT4.Gf.off]; push_cast; ring
  · refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .x); simp only [lay, sl, PT4.Gf.off]; push_cast; ring

/-- the chord caps need the sums only -/
theorem lw_ch (h : E.Ok) {v : I → ℝ} (hv : v ∈ Lw E) (q : Qc' I K R) :
    Ch (vl (fv E v) ((lay E N).o1 q)) (vl (fv E v) ((lay E N).o2 q)) (vl (fv E v) ((lay E N).o3 q)) (vl (fv E v) ((lay E N).o4 q)) := by
  have m := vl_mono (fv_fr E hv.1)
  have O := lay_ok E N h
  refine ⟨m (O.ord q).1, m (O.ord q).2.1, m (O.ord q).2.2, ?_, ?_⟩
  · rcases q with ⟨i, s⟩ | ⟨t, s, b⟩ | k
    · cases s <;> simp only [lay, o1, o2, o3, o4] <;> simp only [vl_even, vl_odd, fv_h, fv_h4] <;> push_cast <;> ring
    · simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_h, fv_s]; push_cast; ring
    · have := hv.2 k
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_s, ES.nt]; simp only [sl, PT4.Gf.off]; push_cast; linarith
  · rcases q with ⟨i, s⟩ | ⟨t, s, b⟩ | k
    · have := hv.1 i
      cases s <;> simp only [lay, o1, o2, o3, o4] <;> simp only [vl_even, vl_odd, fv_h, fv_h4] <;> push_cast <;> linarith
    · have := hv.1 (E.nt t s)
      have a : (sl I t s : ℝ) - hp (E.nt t s) + 3 ≤ 3 * (cm E t s b - hp (E.nt t s)) := by exact_mod_cast (cm_bd E t s b).2.2
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_h, fv_s]; push_cast; linarith
    · have a1 := hv.1 (E.a k); have a2 := hv.1 (E.b k); have a3 := hv.1 (E.c k)
      have g : (0 : ℝ) ≤ E.g k := by rcases h.g01 k with q | q <;> rw [q] <;> norm_num
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_s, ES.nt]; simp only [sl, PT4.Gf.off]; push_cast; linarith

/-- the grid of the layout -/
theorem lay_grid (h : E.Ok) {v0 : I → ℝ} (h0 : E.Sl v0) (n0 : E.Nr v0) :
    Sys0 (lay E N).N1 (lay E N).M1 (Xv E N v0) (Cv E N v0) ∧ (Xv E N v0).card = (lay E N).S.card ∧
    Grid ((lay E N).N1 + (lay E N).S.card + 100 + 1) (mm (lay E N).M1) (col (lay E N).N1 (Xv E N v0)) (fun k => (k : ℝ)) (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0)) := by
  have O := lay_ok E N h
  have V := lay_val E N h h0 n0
  have f0 := fv_fr E h0.bd
  exact ⟨Dat.sys O V, card_XS f0 _, grid_of f0 O.slt O.sod (Dat.sys O V) (Dat.code O V) (Dat.far O) (card_XS f0 _)⟩

theorem lay_small {v : I → ℝ} (h : E.Ok) (hv : v ∈ Lw E) : ∀ t : ℕ, t ≤ 4 → col (lay E N).N1 (Xv E N v) t = t := by
  have O := lay_ok E N h
  have f := fv_fr E hv.1
  refine PT4.Eng.small_of_big (good_XS f O.slt) fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := mem_XS.1 hx
  obtain ⟨j, rfl⟩ := mem_pl E N hp
  rw [vl_odd]
  have h4 : (4 : ℝ) ≤ ((pl j : ℤ) : ℝ) := by exact_mod_cast (pl_od E N j).1
  linarith [(f (pl j : ℤ)).1]

/-- THE RIM VALUES: a rim value at the solution v0 is 0 at all points where the sums hold, or it is there 2/3 of the defect of one square step -/
theorem rim_val (h : E.Ok) {v0 : I → ℝ} (h0 : E.Sl v0) (n0 : E.Nr v0) (κ : (Qc' I K R ⊕ R) ⊕ {d : Ix0 // d.Ok (lay E N).N1 (lay E N).M1 (lay E N).S.card}) {t : ℕ} (ht : t < (lay E N).N1 + (lay E N).S.card + 100 + 1) (r : ℕ)
    (z : (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) κ).F (col (lay E N).N1 (Xv E N v0) t) r = 0) :
    (∀ v ∈ Lw E, (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).F (col (lay E N).N1 (Xv E N v) t) r = 0) ∨
    ∃ s, ∀ v ∈ Lw E, (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).F (col (lay E N).N1 (Xv E N v) t) r = 2 / 3 * dfc E v s := by
  have O := lay_ok E N h
  have V := lay_val E N h h0 n0
  have f0 := fv_fr E h0.bd
  have l0 : v0 ∈ Lw E := ⟨h0.bd, h0.ln⟩
  have t0 : t < nn (lay E N).N1 (Xv E N v0) := by simp only [nn, card_XS f0]; exact ht
  -- the code of the column
  have cc : ∀ v ∈ Lw E, col (lay E N).N1 (Xv E N v) t = vl (fv E v) (xi (col (lay E N).N1 (Xv E N v0) t)) := fun v hv => by
    have fv := fv_fr E hv.1
    rw [cd_eq f0 fv O.slt ht]
    exact (col_code fv O.slt (by simp only [nn, card_XS fv]; exact ht)).1
  have cd := (col_code f0 O.slt t0).2
  rcases κ with (q | s) | d
  · left
    intro v hv
    have z0 : (chord (vl (fv E v0) ((lay E N).o1 q)) (vl (fv E v0) ((lay E N).o2 q)) (vl (fv E v0) ((lay E N).o3 q)) ((lay E N).T (.inl q))).F (col (lay E N).N1 (Xv E N v0) t) r = 0 := z
    show (chord (vl (fv E v) ((lay E N).o1 q)) (vl (fv E v) ((lay E N).o2 q)) (vl (fv E v) ((lay E N).o3 q)) ((lay E N).T (.inl q))).F (col (lay E N).N1 (Xv E N v) t) r = 0
    rw [cc v0 l0] at z0
    rw [cc v hv]
    have a := (sgn_ch' f0 (lw_ch N h l0 q) (xi (col (lay E N).N1 (Xv E N v0) t)) r ((lay E N).T (.inl q))).2
    have b := (sgn_ch' (fv_fr E hv.1) (lw_ch N h hv q) (xi (col (lay E N).N1 (Xv E N v0) t)) r ((lay E N).T (.inl q))).2
    rw [Int.cast_natCast] at a b
    exact b.2 (a.1 z0)
  · have z0 : (sqc ((lay E N).e s) (fv E v0 ((lay E N).e s + 2)) (fv E v0 ((lay E N).e s + 14)) ((lay E N).T (.inr s))).F (col (lay E N).N1 (Xv E N v0) t) r = 0 := z
    rw [cc v0 l0] at z0
    have a := (sgn_sq O V s cd r ((lay E N).T (.inr s))).2
    rw [Int.cast_natCast] at a
    have Q := a.1 z0
    -- the value at another point
    have val : ∀ v ∈ Lw E, (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) (.inl (.inr s))).F (col (lay E N).N1 (Xv E N v) t) r =
        (vl (fv E v) (xi (col (lay E N).N1 (Xv E N v0) t)) - (lay E N).e s) * (vl (fv E v) (xi (col (lay E N).N1 (Xv E N v0) t)) - (lay E N).e s - (14 + v (E.w s))) + kq (v (E.u s)) (v (E.w s)) * (((r : ℝ) - (lay E N).T (.inr s)) ^ 2 - 25) := by
      intro v hv
      show (sqc ((lay E N).e s) (fv E v ((lay E N).e s + 2)) (fv E v ((lay E N).e s + 14)) ((lay E N).T (.inr s))).F (col (lay E N).N1 (Xv E N v) t) r = _
      rw [cc v hv, sqc_F, (lay_e N v s).1, (lay_e N v s).2.1]
    generalize xi (col (lay E N).N1 (Xv E N v0) t) = y at *
    have sq : ∀ b : ℤ, ((r : ℤ) - (lay E N).T (.inr s) = b ∨ (r : ℤ) - (lay E N).T (.inr s) = -b) → ((r : ℝ) - (lay E N).T (.inr s)) ^ 2 = (b : ℝ) ^ 2 := by
      intro b hb
      have : ((r : ℝ) - (lay E N).T (.inr s)) = (((r : ℤ) - (lay E N).T (.inr s) : ℤ) : ℝ) := by push_cast; ring
      rw [this]
      rcases hb with hb | hb <;> rw [hb] <;> push_cast <;> ring
    rcases Q with ⟨q1, q2⟩ | ⟨q1 | q1, q2⟩ | ⟨q1, q2⟩
    · right
      refine ⟨s, fun v hv => ?_⟩
      have e : y = 2 * ((lay E N).e s - 2) + 1 := by omega
      have um := h.um v hv.1 hv.2 s
      rw [val v hv, sq 1 q2, e, vl_odd, (lay_e N v s).2.2]
      unfold dfc kq
      rw [um]; push_cast; ring
    · left
      intro v hv
      have e : y = 2 * (lay E N).e s := by omega
      rw [val v hv, sq 5 q2, e, vl_even]; push_cast; ring
    · left
      intro v hv
      have e : y = 2 * ((lay E N).e s + 14) + 1 := by omega
      rw [val v hv, sq 5 q2, e, vl_odd, (lay_e N v s).2.1]; push_cast; ring
    · left
      intro v hv
      have e : y = 2 * ((lay E N).e s + 2) + 1 := by omega
      rw [val v hv, sq 7 q2, e, vl_odd, (lay_e N v s).1]
      unfold kq; push_cast; ring
  · left
    intro v hv
    have fv := fv_fr E hv.1
    exact (c0_same (good_XS f0 O.slt) (good_XS fv O.slt) (by rw [card_XS f0, card_XS fv]) t0 (cd_eq f0 fv O.slt ht) (by rw [card_XS f0]; exact d.2) r).2.1 z

end

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

/-- the index type of the caps -/
abbrev Kp (E : ES I K R) (N : ℕ) : Type := (Qc' I K R ⊕ R) ⊕ {d : PT4.Arith.Ix0 // d.Ok (lay E N).N1 (lay E N).M1 (lay E N).S.card}

/-- the number of the columns -/
noncomputable abbrev nc (E : ES I K R) (N : ℕ) : ℕ := (lay E N).N1 + (lay E N).S.card + 100 + 1

variable {E : ES I K R}

/-- the polytope of a solution in the layout -/
noncomputable abbrev PS (N : ℕ) (h : E.Ok) (hn : ∀ v, E.Sl v → E.Nr v) {v0 : I → ℝ} (h0 : E.Sl v0) : VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card → Fin 4 → ℝ :=
  Qc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) (lay_grid N h h0 (hn v0 h0)).2.1

end

end PT4.PrintedJ
