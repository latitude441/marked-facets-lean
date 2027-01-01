/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.BaseHost
public import Library.Universal.Lay
public import MarkedFacets.ShortPaper.OneUnknown

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemmas 7.1, 7.3 and 9.1 of the short paper on realization spaces, for the printed list of caps

The list is `PT4.Gf.lay` (file `Library.Universal.Lay`) with the printed sizes `N_1 = N + 48 n + 96 m + 196`, `M_1 = 20 c + 20`. The release proves the same facts (`MarkedFacets.st_arsign`, `MarkedFacets.st_basefacts`) for a longer list with other sizes.
Section 1 repeats the steps of the release proof of `st_basefacts` for any list with the properties `Lst.Ok`; Section 2 proves Lemma 7.1 and `Lst.Ok` for the printed list; Section 3 is Lemma 7.3; Section 4 is Lemma 9.1.
-/

open Module PT4.Arith PT4.Cls PL.M1

namespace MarkedFacets.ShortPaper

/-! ## 1. A list of caps -/

/-- a family of lists of caps: for each parameter `y` the further columns `X y` and the caps of the arithmetic `C y` -/
structure Lst where
  Y : Type
  ι : Type
  N1 : ℕ
  M1 : ℕ
  cL : ℕ
  X : Y → Finset ℝ
  C : Y → ι → Ell

namespace Lst

/-- the properties of the list that are used -/
structure Ok (B : Lst) : Prop where
  fin : Finite B.ι
  card : ∀ y, (B.X y).card = B.cL
  fr : ∀ y, FrameCols B.N1 (B.X y)
  fu : ∀ y, Fur B.N1 B.M1 (B.X y) (B.C y)
  xi_eq : ∀ y y' (t : ℕ), t < nc B.N1 B.cL → xi (col B.N1 (B.X y) t) = xi (col B.N1 (B.X y') t)
  sg : ∀ y y' κ (t r : ℕ), t < nc B.N1 B.cL → SignType.sign ((B.C y κ).F (col B.N1 (B.X y) t) r) = SignType.sign ((B.C y' κ).F (col B.N1 (B.X y') t) r)
  z0 : ∀ y κ, 0 < (B.C y κ).F 0 0
  M0 : 0 < B.M1

variable (B : Lst)

/-- the names of all caps of 𝓒: the caps of the arithmetic and the frame caps -/
abbrev Cp : Type := B.ι ⊕ {d : Ix0 // d.Ok B.N1 B.M1 B.cL}
/-- the number of the columns; the number of the rows is `mm B.M1 = M_1 + 101` -/
abbrev nC : ℕ := nc B.N1 B.cL
/-- the columns: the integers `0, .., N_1 + 100` and the numbers `X y`, in their order -/
noncomputable abbrev xc (y : B.Y) : Fin B.nC → ℝ := xs B.N1 (B.X y) B.cL
/-- the rows `0, .., M_1 + 100` -/
abbrev zc : Fin (mm B.M1) → ℝ := zs B.M1
/-- THE SET 𝓒(y) OF THE CAPS -/
noncomputable def cap (y : B.Y) : B.Cp → E4 →ᵃ[ℝ] ℝ
  | .inl κ => capF (B.C y κ)
  | .inr d => frameF B.N1 B.M1 (B.X y) B.cL d
/-- THE VALID CELLS 𝓞: the cells at which no cap of 𝓒 is negative -/
def Out (y : B.Y) : Set (Cell B.nC (mm B.M1)) := {σ | ∀ κ, 0 ≤ B.cap y κ (cel (B.xc y) B.zc σ)}

variable {B}

theorem cap_EE (y : B.Y) : B.cap y = fun κ => capF (EE B.N1 B.M1 B.cL (B.X y) (B.C y) κ) := by
  funext κ; rcases κ with κ | d <;> rfl

theorem finL : Finite {d : Ix0 // d.Ok B.N1 B.M1 B.cL} := by
  let f : (Fin (mm B.M1 + B.N1 + B.cL + 200) × Fin 3 × Fin 9) → Ix0 := fun p => match p.2.2 with
    | 0 => .rdom p.1 p.2.1 | 1 => .rD p.1 | 2 => .rX p.1 | 3 => .cdom p.1 p.2.1 | 4 => .cD p.1 | 5 => .cX p.1 | 6 => .L1 | 7 => .L2 | 8 => .L3
  refine (Set.finite_coe_iff (s := {d : Ix0 | d.Ok B.N1 B.M1 B.cL})).2 (Set.Finite.subset (Set.finite_range f) ?_)
  intro d hd
  have hd : d.Ok B.N1 B.M1 B.cL := hd
  have z : 0 < mm B.M1 + B.N1 + B.cL + 200 := by omega
  cases d with
  | rdom j s => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, s, 0), rfl⟩
  | rD j => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, 0, 1), rfl⟩
  | rX j => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, 0, 2), rfl⟩
  | cdom j s => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, s, 3), rfl⟩
  | cD j => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, 0, 4), rfl⟩
  | cX j => exact ⟨(⟨j, by simp only [Ix0.Ok] at hd; simp only [mm]; omega⟩, 0, 5), rfl⟩
  | L1 => exact ⟨(⟨0, z⟩, 0, 6), rfl⟩
  | L2 => exact ⟨(⟨0, z⟩, 0, 7), rfl⟩
  | L3 => exact ⟨(⟨0, z⟩, 0, 8), rfl⟩

theorem finCp (O : B.Ok) : Finite B.Cp := by have := finL (B := B); have := O.fin; unfold Cp; infer_instance

theorem xc_mono (O : B.Ok) (y : B.Y) : StrictMono (B.xc y) := xs_mono (O.fr y).good (O.card y)

theorem zc_mono : StrictMono B.zc := zs_mono _

theorem lt_nn (O : B.Ok) (y : B.Y) (t : Fin B.nC) : t.1 < nn B.N1 (B.X y) := by have := t.2; simp only [nn, O.card y]; exact this

/-- the signs of all caps do not depend on y -/
theorem sgn_eq (O : B.Ok) (y y' : B.Y) : sgn (B.xc y) B.zc (B.cap y) = sgn (B.xc y') B.zc (B.cap y') := by
  funext κ ⟨t, r⟩
  show SignType.sign (B.cap y κ (PL.M1.pt (B.xc y t), PL.M1.pt (r.1 : ℝ))) = SignType.sign (B.cap y' κ (PL.M1.pt (B.xc y' t), PL.M1.pt (r.1 : ℝ)))
  rcases κ with κ | d
  · show SignType.sign (capF _ _) = SignType.sign (capF _ _)
    rw [capF_cel, capF_cel]
    exact O.sg y y' κ t r t.2
  · show SignType.sign (capF _ _) = SignType.sign (capF _ _)
    rw [capF_cel, capF_cel]
    exact frame_same (O.fr y) (O.fr y') (O.card y) (O.card y') d t.2 (O.xi_eq y y' t t.2) r

theorem out_eq (O : B.Ok) (y y' : B.Y) : B.Out y = B.Out y' := by
  have s := sgn_eq O y y'
  ext σ
  have h : ∀ κ, 0 ≤ B.cap y κ (cel (B.xc y) B.zc σ) ↔ 0 ≤ B.cap y' κ (cel (B.xc y') B.zc σ) := fun κ => by
    have := congrFun (congrFun s κ) σ
    rw [← not_lt, ← not_lt, ← sgn_neg (φ := B.cap y), ← sgn_neg (φ := B.cap y'), this]
  show (∀ κ, _) ↔ (∀ κ, _)
  simp only [h]

theorem S_all (O : B.Ok) (y : B.Y) : S0 (B.xc y) B.zc (B.cap y) ∧ S1 (B.xc y) B.zc (B.cap y) ∧
    ∀ κ (σ : Cell B.nC (mm B.M1)), B.cap y κ (cel (B.xc y) B.zc σ) < 0 → 0 < σ.1.1 ∧ σ.1.1 + 1 < B.nC ∧ 0 < σ.2.1 ∧ σ.2.1 + 1 < mm B.M1 := by
  rw [cap_EE]; exact gen_S (O.fr y) (O.fu y) (O.card y)


/-- all caps are positive at the cell (0,0) -/
theorem zero_pos (O : B.Ok) (y : B.Y) (κ : B.Cp) (h : 0 < B.nC) (h' : 0 < mm B.M1) : 0 < B.cap y κ (cel (B.xc y) B.zc (⟨0, h⟩, ⟨0, h'⟩)) := by
  have c0 : col B.N1 (B.X y) 0 = 0 := col_first (O.fr y).good
  rcases κ with κ | d
  · show 0 < capF (B.C y κ) (PL.M1.pt (col B.N1 (B.X y) 0), PL.M1.pt ((0 : ℕ) : ℝ))
    rw [capF_cel, c0, Nat.cast_zero]; exact O.z0 y κ
  · show 0 < capF _ (PL.M1.pt (col B.N1 (B.X y) 0), PL.M1.pt ((0 : ℕ) : ℝ))
    rw [capF_cel]
    have b := (O.fr y).big
    have b' : (10 : ℝ) ≤ B.N1 := by exact_mod_cast b
    by_contra k
    exact absurd (frame_in (O.fr y) (O.card y) d h (r := 0) (by rw [c0]; linarith) O.M0) k

/-- the zeros of the caps are in 𝓞 -/
theorem rim_out (O : B.Ok) (y : B.Y) (κ : B.Cp) (σ : Cell B.nC (mm B.M1)) (h : B.cap y κ (cel (B.xc y) B.zc σ) = 0) : σ ∈ B.Out y := by
  intro κ'
  by_contra k
  by_cases e : κ' = κ
  · rw [e, h] at k; exact k le_rfl
  · exact ((S_all O y).1 κ' κ e σ (not_le.1 k)).ne' h

/-- a cell with column >= N1 or row >= M1 at which no frame cap is <= 0 is in 𝓞 -/
theorem free_out (O : B.Ok) (y : B.Y) (σ : Cell B.nC (mm B.M1)) (h : B.N1 + B.cL ≤ σ.1.1 ∨ B.M1 ≤ σ.2.1)
    (k : ∀ d : Ix0, ¬ Non B.N1 B.M1 B.cL σ.1.1 (xi (B.xc y σ.1)) σ.2.1 d) : σ ∈ B.Out y := by
  have hc := O.card y
  have cc : B.N1 + B.cL ≤ σ.1.1 → (B.N1 : ℝ) ≤ B.xc y σ.1 := fun h => by
    have q := PT4.Arith.col_cases (O.fr y).good (lt_nn O y σ.1)
    rw [hc] at q
    rcases q with q | q
    · omega
    · show _ ≤ col _ _ _
      rw [q.2.2]
      have : ((B.N1 + B.cL : ℕ) : ℝ) ≤ σ.1.1 := by exact_mod_cast h
      push_cast at this; linarith
  intro κ
  rcases κ with κ | d
  · show 0 ≤ capF (B.C y κ) (PL.M1.pt (B.xc y σ.1), PL.M1.pt (σ.2.1 : ℝ))
    rw [capF_cel]
    refine ((O.fu y).sys.I1 κ _ _ ?_).le
    rcases h with h | h
    · exact Or.inl (cc h)
    · right; exact_mod_cast h
  · show 0 ≤ capF _ (PL.M1.pt (col B.N1 (B.X y) σ.1), PL.M1.pt (σ.2.1 : ℝ))
    rw [capF_cel]
    exact (frame_pos (O.fr y) hc d σ.1.2 (k d.1)).le

/-- the cells of the first and last row and column are in 𝓞 -/
theorem border_out (O : B.Ok) (y : B.Y) (σ : Cell B.nC (mm B.M1)) (h : σ.1.1 = 0 ∨ σ.1.1 + 1 = B.nC ∨ σ.2.1 = 0 ∨ σ.2.1 + 1 = mm B.M1) : σ ∈ B.Out y :=
  fun κ => not_lt.1 fun k => by have := (S_all O y).2.2 κ σ k; omega

/-- each row has three cells in 𝓞 -/
theorem row3 (O : B.Ok) (y : B.Y) (r : Fin (mm B.M1)) : ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y := by
  have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
  have key : ∀ q : ℕ, 0 < q → q < 100 → (∀ d : Ix0, ¬ Non B.N1 B.M1 B.cL ((B.N1 + q + B.cL : ℕ) : ℤ) (2 * (B.N1 + q : ℤ)) (r.1 : ℕ) d) →
      ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y := by
    intro q q0 q1 h
    refine ⟨⟨0, by omega⟩, ⟨B.N1 + B.cL + 100, by omega⟩, ⟨B.N1 + q + B.cL, by omega⟩, by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega,
      border_out O y _ (Or.inl rfl), border_out O y _ (Or.inr (Or.inl rfl)), free_out O y _ (Or.inl (by dsimp only; omega)) fun d => ?_⟩
    have e : xi (B.xc y ⟨B.N1 + q + B.cL, by omega⟩) = 2 * (B.N1 + q : ℤ) := by
      have := (PT4.Arith.free_col ((O.fr y).good) (q := q) (by omega)).2
      rw [O.card y] at this; exact this
    dsimp only
    rw [e]; exact h d
  by_cases hr : B.M1 ≤ r.1 ∧ r.1 ≤ B.M1 + 34
  · exact key 35 (by norm_num) (by norm_num) fun d => by have := Base.fr_row (N1 := B.N1) (k := B.cL) hr d; push_cast at this ⊢; exact this
  · exact key 97 (by norm_num) (by norm_num) fun d => by have := PT4.Arith.free1 (N1 := B.N1) (M1 := B.M1) (k := B.cL) (q := 97) (z := r.1) (by omega) (by omega) d; push_cast at this ⊢; exact this

/-- each column has three cells in 𝓞 -/
theorem col3 (O : B.Ok) (y : B.Y) (t : Fin B.nC) : ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y := by
  have ce := PT4.Arith.cell ((O.fr y).good) (lt_nn O y t)
  rw [O.card y] at ce
  have mv : mm B.M1 = B.M1 + 100 + 1 := rfl
  have key : ∀ q : ℕ, 0 < q → q < 100 → (∀ d : Ix0, ¬ Non B.N1 B.M1 B.cL t.1 (xi (B.xc y t)) ((B.M1 + q : ℕ) : ℤ) d) →
      ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y := by
    intro q q0 q1 h
    refine ⟨⟨0, by omega⟩, ⟨B.M1 + 100, by omega⟩, ⟨B.M1 + q, by omega⟩, by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega, by simp only [ne_eq, Fin.mk.injEq]; omega,
      border_out O y _ (Or.inr (Or.inr (Or.inl rfl))), border_out O y _ (Or.inr (Or.inr (Or.inr rfl))), free_out O y _ (Or.inr (by dsimp only; omega)) h⟩
  by_cases h1 : B.N1 + B.cL ≤ t.1 ∧ t.1 ≤ B.N1 + B.cL + 34
  · exact key 59 (by norm_num) (by norm_num) (Base.fr_col ce (Or.inr (Or.inl ⟨rfl, h1⟩)))
  by_cases h2 : B.N1 + B.cL + 60 ≤ t.1 ∧ t.1 ≤ B.N1 + B.cL + 94
  · exact key 45 (by norm_num) (by norm_num) (Base.fr_col ce (Or.inr (Or.inr ⟨rfl, h2⟩)))
  · exact key 97 (by norm_num) (by norm_num) (Base.fr_col ce (Or.inl ⟨rfl, by omega⟩))

/-- a frame cap at the cell with the numbers t, r -/
theorem frame_at (y : B.Y) (d : {d : Ix0 // d.Ok B.N1 B.M1 B.cL}) (t : Fin B.nC) (r : Fin (mm B.M1)) :
    B.cap y (.inr d) (cel (B.xc y) B.zc (t, r)) = (cap0 B.N1 B.M1 (B.X y) d.1).F (col B.N1 (B.X y) t) (r.1 : ℝ) := by
  show capF _ (PL.M1.pt (col B.N1 (B.X y) t), PL.M1.pt (r.1 : ℝ)) = _
  rw [capF_cel]

theorem three_rows (O : B.Ok) (y : B.Y) (j : ℕ) (h0 : 1 ≤ j) (h1 : j + 1 < mm B.M1) :
    ∃ i : Fin 3 → Fin B.nC, (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
      B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j + 1, h1⟩)) = 0 ∧
      B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j + 1, h1⟩)) = 0 ∧
      ∃ t, t ≠ i s ∧ t ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (t, ⟨j, by omega⟩)) = 0 := by
  have hg := (O.fr y).good
  have hc := O.card y
  have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
  have hp := PT4.Arith.PR_spec B.N1 B.M1 j
  have cc : ∀ a : ℕ, B.N1 ≤ a → a ≤ B.N1 + 100 → col B.N1 (B.X y) (a + B.cL) = a := fun a h h' => by
    have := PT4.Arith.col_int hg h h'; rwa [hc] at this
  have jm : (((j - 1 : ℕ) : ℝ)) = j - 1 := by rw [Nat.cast_sub h0]; norm_num
  have jp : (((j + 1 : ℕ) : ℝ)) = j + 1 := by push_cast; ring
  have a0 : ∀ s : Fin 3, PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + B.cL + 1 < B.nC := fun s => by have := s.2; omega
  refine ⟨fun s => ⟨PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + B.cL, by have := a0 s; omega⟩, fun s s' ne => ⟨fun e => ?_, fun e => ?_⟩, fun s => ?_⟩
  · have := congrArg Fin.val e; dsimp only at this; exact ne (Fin.ext (by omega))
  · have := congrArg Fin.val e; rw [nxt_val] at this; dsimp only at this; rw [ite_eq_left (a0 s)] at this; omega
  · have nx : nxt (⟨PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + B.cL, by have := a0 s; omega⟩ : Fin B.nC) = ⟨PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + 1 + B.cL, by have := a0 s; omega⟩ :=
      Fin.ext (by rw [nxt_val]; dsimp only; rw [ite_eq_left (a0 s)]; omega)
    have b := s.2
    have ok : (Ix0.rdom j s).Ok B.N1 B.M1 B.cL := by simp only [Ix0.Ok]; simp only [mm] at h1; omega
    have e1 := cc (PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2)) (by omega) (by omega)
    have e2 := cc (PR B.N1 B.M1 j + 1 + 4 * (s : ℕ) + 2 * (j % 2) + 1) (by omega) (by omega)
    have e3 := cc (PR B.N1 B.M1 j + 4 * (s : ℕ) + 2 * (j % 2)) (by omega) (by omega)
    refine ⟨.inr ⟨.rdom j s, ok⟩, ?_, ?_, ?_, ?_, ⟨PR B.N1 B.M1 j + 4 * (s : ℕ) + 2 * (j % 2) + B.cL, by have := a0 s; omega⟩, ?_, ?_, ?_⟩
    · rw [frame_at]; dsimp only; rw [e1, jm]; simp only [cap0, eD, Ell.F]; ring
    · rw [frame_at]; dsimp only; rw [e1, jp]; simp only [cap0, eD, Ell.F]; ring
    · rw [nx, frame_at]; dsimp only; rw [e2, jm]; simp only [cap0, eD, Ell.F]; push_cast; ring
    · rw [nx, frame_at]; dsimp only; rw [e2, jp]; simp only [cap0, eD, Ell.F]; push_cast; ring
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [nx]; intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [frame_at]; dsimp only; rw [e3]; simp only [cap0, eD, Ell.F]; push_cast; ring

theorem three_cols (O : B.Ok) (y : B.Y) (t : ℕ) (h0 : 1 ≤ t) (h1 : t + 1 < B.nC) :
    ∃ i : Fin 3 → Fin (mm B.M1), (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
      B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, i s)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, i s)) = 0 ∧
      B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, nxt (i s))) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, nxt (i s))) = 0 ∧
      ∃ r, r ≠ i s ∧ r ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t, by omega⟩, r)) = 0 := by
  have hg := (O.fr y).good
  have hc := O.card y
  have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
  have n' : nn B.N1 (B.X y) = B.nC := by simp only [nn, hc]
  have hp := PT4.Arith.PC_spec (B.N1 + B.cL) B.M1 t
  have m1 := PT4.Arith.col_mono hg (by omega : t - 1 < t) (by omega)
  have m2 := PT4.Arith.col_mono hg (by omega : t < t + 1) (by omega)
  have a0 : ∀ s : Fin 3, PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) + 1 < mm B.M1 := fun s => by have := s.2; simp only [mm]; omega
  refine ⟨fun s => ⟨PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2), by have := a0 s; omega⟩, fun s s' ne => ⟨fun e => ?_, fun e => ?_⟩, fun s => ?_⟩
  · have := congrArg Fin.val e; dsimp only at this; exact ne (Fin.ext (by omega))
  · have := congrArg Fin.val e; rw [nxt_val] at this; dsimp only at this; rw [ite_eq_left (a0 s)] at this; omega
  · have nx : nxt (⟨PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2), by have := a0 s; omega⟩ : Fin (mm B.M1)) = ⟨PC (B.N1 + B.cL) B.M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2) + 1, a0 s⟩ :=
      Fin.ext (by rw [nxt_val]; dsimp only; rw [ite_eq_left (a0 s)])
    have b := s.2
    have ok : (Ix0.cdom t s).Ok B.N1 B.M1 B.cL := by simp only [Ix0.Ok]; omega
    have FF : ∀ x z : ℝ, (cap0 B.N1 B.M1 (B.X y) (.cdom t s)).F x z = _ := fun x z => PT4.Arith.eC_F m1 m2 x _ z
    rw [hc] at FF
    refine ⟨.inr ⟨.cdom t s, ok⟩, ?_, ?_, ?_, ?_, ⟨PC (B.N1 + B.cL) B.M1 t + 4 * (s : ℕ) + 2 * (t % 2), by have := a0 s; omega⟩, ?_, ?_, ?_⟩
    · rw [frame_at, FF]; dsimp only; ring
    · rw [frame_at, FF]; dsimp only; ring
    · rw [nx, frame_at, FF]; dsimp only; push_cast; ring
    · rw [nx, frame_at, FF]; dsimp only; push_cast; ring
    · intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [nx]; intro e; have := congrArg Fin.val e; dsimp only at this; omega
    · rw [frame_at, FF]; dsimp only
      have p1 : col B.N1 (B.X y) t - col B.N1 (B.X y) (t - 1) ≠ 0 := by linarith
      have p2 : col B.N1 (B.X y) (t + 1) - col B.N1 (B.X y) t ≠ 0 := by linarith
      rw [show (col B.N1 (B.X y) t - col B.N1 (B.X y) (t - 1)) * (col B.N1 (B.X y) t - col B.N1 (B.X y) (t + 1)) =
        -((col B.N1 (B.X y) t - col B.N1 (B.X y) (t - 1)) * (col B.N1 (B.X y) (t + 1) - col B.N1 (B.X y) t)) by ring, neg_div, div_self (mul_ne_zero p1 p2)]
      push_cast; ring

/-- a polynomial of degree 2 with three zeros is 0 -/
theorem quad0 {c b a z1 z2 z3 : ℝ} (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3) (h1 : c + b * z1 + a * z1 ^ 2 = 0) (h2 : c + b * z2 + a * z2 ^ 2 = 0) (h3 : c + b * z3 + a * z3 ^ 2 = 0) :
    c = 0 ∧ b = 0 ∧ a = 0 := by
  have e1 : b + a * (z1 + z2) = 0 := (mul_eq_zero.1 (by linear_combination h1 - h2 : (z1 - z2) * (b + a * (z1 + z2)) = 0)).resolve_left (sub_ne_zero.2 h12)
  have e2 : b + a * (z1 + z3) = 0 := (mul_eq_zero.1 (by linear_combination h1 - h3 : (z1 - z3) * (b + a * (z1 + z3)) = 0)).resolve_left (sub_ne_zero.2 h13)
  have e3 : a = 0 := (mul_eq_zero.1 (by linear_combination e1 - e2 : (z2 - z3) * a = 0)).resolve_left (sub_ne_zero.2 h23)
  subst e3
  have e4 : b = 0 := by linear_combination e1
  subst e4
  exact ⟨by linear_combination h1, rfl, rfl⟩

/-- the line through two columns -/
theorem line2 {c b a x1 x2 : ℝ} (h : x1 ≠ x2) (h1 : c + b * x1 + a * x1 ^ 2 = 0) (h2 : c + b * x2 + a * x2 ^ 2 = 0) : b = -(a * (x1 + x2)) ∧ c = a * (x1 * x2) := by
  have e1 : b + a * (x1 + x2) = 0 := (mul_eq_zero.1 (by linear_combination h1 - h2 : (x1 - x2) * (b + a * (x1 + x2)) = 0)).resolve_left (sub_ne_zero.2 h)
  have e2 : b = -(a * (x1 + x2)) := by linear_combination e1
  subst e2
  exact ⟨rfl, by linear_combination h1⟩

/-- (B4) for the sides of A -/
theorem ker_col (O : B.Ok) (y : B.Y) (t : Fin B.nC) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, colSide (B.xc y) t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • colSide (B.xc y) t := by
  have n3 : 3 ≤ B.nC := by have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
                           omega
  have mo := xc_mono O y
  obtain ⟨r1, r2, r3, n12, n13, n23, o1, o2, o3⟩ := col3 O y t
  obtain ⟨r, -, -, -, -, -, o4, -, -⟩ := col3 O y (nxt t)
  have z : ∀ r, colSide (B.xc y) t (cel (B.xc y) B.zc (t, r)) = 0 := fun r => (side_sign mo t t).2.2 (Or.inl rfl)
  have z' : colSide (B.xc y) t (cel (B.xc y) B.zc (nxt t, r)) = 0 := (side_sign mo t (nxt t)).2.2 (Or.inr rfl)
  have h1 := h _ o1 (z _); have h2 := h _ o2 (z _); have h3 := h _ o3 (z _); have h4 := h _ o4 z'
  simp only [cel] at h1 h2 h3 h4
  rw [F_cell] at h1 h2 h3 h4
  have rn : ∀ {r r' : Fin (mm B.M1)}, r ≠ r' → B.zc r ≠ B.zc r' := fun h e => h (zc_mono.injective e)
  have f1 := F_apply f
  generalize f.linear ((1, 0), (0, 0)) = b at *
  generalize f.linear ((0, 1), (0, 0)) = a at *
  generalize f.linear ((0, 0), (1, 0)) = b' at *
  generalize f.linear ((0, 0), (0, 1)) = a' at *
  generalize f 0 = c at *
  obtain ⟨q1, q2, q3⟩ := quad0 (c := c + b * B.xc y t + a * B.xc y t ^ 2) (b := b') (a := a') (rn n12) (rn n13) (rn n23) h1 h2 h3
  subst q2 q3
  obtain ⟨e1, e2⟩ := line2 (fun e => (nxt_ne n3 t).1 (mo.injective e).symm) q1 (by linear_combination h4 : c + b * B.xc y (nxt t) + a * B.xc y (nxt t) ^ 2 = 0)
  refine ⟨a * (if t.1 + 1 < B.nC then (1 : ℝ) else -1), ?_⟩
  ext p
  rw [f1 p, smA, colSide_apply, side_apply, e1, e2]
  split_ifs <;> ring

/-- (B4) for the sides of B -/
theorem ker_row (O : B.Ok) (y : B.Y) (t : Fin (mm B.M1)) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, rowSide B.zc t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • rowSide B.zc t := by
  have n3 : 3 ≤ mm B.M1 := by simp only [mm]; omega
  have mo := xc_mono O y
  obtain ⟨r1, r2, r3, n12, n13, n23, o1, o2, o3⟩ := row3 O y t
  obtain ⟨r, -, -, -, -, -, o4, -, -⟩ := row3 O y (nxt t)
  have z : ∀ r, rowSide B.zc t (cel (B.xc y) B.zc (r, t)) = 0 := fun r => (side_sign zc_mono t t).2.2 (Or.inl rfl)
  have z' : rowSide B.zc t (cel (B.xc y) B.zc (r, nxt t)) = 0 := (side_sign zc_mono t (nxt t)).2.2 (Or.inr rfl)
  have h1 := h _ o1 (z _); have h2 := h _ o2 (z _); have h3 := h _ o3 (z _); have h4 := h _ o4 z'
  simp only [cel] at h1 h2 h3 h4
  rw [F_cell] at h1 h2 h3 h4
  have rn : ∀ {r r' : Fin B.nC}, r ≠ r' → B.xc y r ≠ B.xc y r' := fun h e => h (mo.injective e)
  have f1 := F_apply f
  generalize f.linear ((1, 0), (0, 0)) = b at *
  generalize f.linear ((0, 1), (0, 0)) = a at *
  generalize f.linear ((0, 0), (1, 0)) = b' at *
  generalize f.linear ((0, 0), (0, 1)) = a' at *
  generalize f 0 = c at *
  obtain ⟨q1, q2, q3⟩ := quad0 (c := c + b' * B.zc t + a' * B.zc t ^ 2) (b := b) (a := a) (rn n12) (rn n13) (rn n23) (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)
  subst q2 q3
  obtain ⟨e1, e2⟩ := line2 (fun e => (nxt_ne n3 t).1 (zc_mono.injective e).symm) q1 (by linear_combination h4 : c + b' * B.zc (nxt t) + a' * B.zc (nxt t) ^ 2 = 0)
  refine ⟨a' * (if t.1 + 1 < mm B.M1 then (1 : ℝ) else -1), ?_⟩
  ext p
  rw [f1 p, smA, rowSide_apply, side_apply, e1, e2]
  split_ifs <;> ring

/-- a cap of a system is known from its zeros, up to a factor -/
theorem cap_ker {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell} (hc : X.card = c) (hS : Sys0 N1 M1 X C) (κ : ι ⊕ {d : Ix0 // d.Ok N1 M1 c}) (f : E4 →ᵃ[ℝ] ℝ)
    (h : ∀ t < nc N1 c, ∀ r < mm M1, (EE N1 M1 c X C κ).F (col N1 X t) (r : ℝ) = 0 → f (PL.M1.pt (col N1 X t), PL.M1.pt (r : ℝ)) = 0) : ∃ k : ℝ, f = k • capF (EE N1 M1 c X C κ) := by
  subst hc
  rw [PT4.Cls.EE_cap] at *
  let e : Fin 5 → ℝ := ![f 0, f.linear ((1, 0), (0, 0)), f.linear ((0, 1), (0, 0)), f.linear ((0, 0), (1, 0)), f.linear ((0, 0), (0, 1))]
  obtain ⟨k, hk⟩ := PT4.Cls.kernel hS κ e fun t r q => by
    have := h t.val (ZMod.val_lt t) r.val (ZMod.val_lt r) q
    rw [F_apply] at this
    show e 0 + _ * e 1 + _ * e 2 + _ * e 3 + _ * e 4 = 0
    simp only [e, Matrix.cons_val]
    simp only [PL.M1.pt] at this
    simp only [PT4.Arith.pt]
    linear_combination this
  refine ⟨k, ?_⟩
  ext p
  have v := fun i => congrFun hk i
  have v0 := v 0; have v1 := v 1; have v2 := v 2; have v3 := v 3; have v4 := v 4
  simp only [e, Matrix.cons_val, Pi.smul_apply, Ell.vec, smul_eq_mul] at v0 v1 v2 v3 v4
  rw [F_apply, smA, capF_apply, v0, v1, v2, v3, v4]; ring

/-- (B4) for the caps -/
theorem ker_cap (O : B.Ok) (y : B.Y) (κ : B.Cp) (f : E4 →ᵃ[ℝ] ℝ) (h : ∀ σ ∈ B.Out y, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) :
    ∃ k : ℝ, f = k • B.cap y κ := by
  rw [cap_EE]
  refine cap_ker (O.card y) (O.fu y).sys κ f fun t ht r hr q => ?_
  have q' : B.cap y κ (cel (B.xc y) B.zc (⟨t, ht⟩, ⟨r, hr⟩)) = 0 := by
    rw [cap_EE]; show capF _ (PL.M1.pt (col B.N1 (B.X y) t), PL.M1.pt (r : ℝ)) = 0
    rw [capF_cel]; exact q
  exact h _ (rim_out O y κ _ q') q'


end Lst

/-! ## 2. The printed list -/

section
open PT4.Gf
variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (N : ℕ)

/-- HAND PROOF. The least column of a cap is `P_i - 5 ≥ 10`, or `P_i + x`, or a column of a block. The largest one is `π + Δ`, or `P° + 32`, or `e + 16`; all are at most `N_1 - 3`. FIDELITY. A help lemma: the codes of the columns at which a cap is `≤ 0` (`2 m` is the integer `m`, `2 p + 1` the column at the place `p`). -/
theorem code_range (h : E.Ok) (κ : Qc' I K R ⊕ R) (y z : ℤ) (hh : (lay E N).H κ y z ∨ (lay E N).Rm κ y z) : 20 ≤ y ∧ y ≤ 2 * (((lay E N).N1 : ℤ) - 3) := by
  have O := lay_ok E N h
  have en : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
  rcases κ with q | r
  · have kk : (lay E N).o1 q ≤ y ∧ y ≤ (lay E N).o2 q := by
      have o := O.ord q
      rcases hh with hh | hh
      · have hh : CH _ _ _ _ _ _ _ := hh
        unfold CH at hh; omega
      · have hh : CR _ _ _ _ _ _ _ := hh
        unfold CR at hh; omega
    have b : 20 ≤ (lay E N).o1 q ∧ (lay E N).o2 q ≤ 2 * (((lay E N).N1 : ℤ) - 3) := by
      rw [en]
      rcases q with ⟨i, s⟩ | ⟨t, s, b⟩ | k
      · have b1 := hp_lt' i
        have b2 : 15 ≤ hp i := by unfold hp; omega
        cases s <;> simp only [lay, o1, o2] <;> push_cast <;> omega
      · have b1 := hp_lt (E.nt t s) t s
        have b2 : 15 ≤ hp (E.nt t s) := by unfold hp; omega
        have b3 := sl_lt (I := I) t s
        have b4 := cm_bd E t s b
        simp only [lay, o1, o2]; push_cast; omega
      · have b3 := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x
        have g := h.g01 k
        simp only [sl, PT4.Gf.off] at b3
        simp only [lay, o1, o2, sl, PT4.Gf.off]; push_cast
        have : 24 ≤ bk I (Sum.inl k : K ⊕ R) := by unfold bk; omega
        omega
    omega
  · have b3 := sl_lt (I := I) (Sum.inr r : K ⊕ R) .x
    simp only [sl, PT4.Gf.off] at b3
    have b4 : 24 ≤ bk I (Sum.inr r : K ⊕ R) := by unfold bk; omega
    have ee : (lay E N).e r = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 := rfl
    have b := bt_all (y - 2 * (lay E N).e r)
    rw [ee] at b
    rcases hh with hh | hh
    · have hh : QH (y - 2 * (lay E N).e r) _ := hh
      unfold QH at hh
      rw [ee] at hh; omega
    · have hh : QR (y - 2 * (lay E N).e r) _ := hh
      unfold QR at hh
      rw [ee] at hh; omega

/-- **The printed list of caps.** The columns and the formulas of the caps of the arithmetic at a solution `v`: 1. the three home caps, 2. the two copy caps, 3. the sum cap, 4. a chord cap, 5. the columns of a square cap, 6. the square cap, 7. the centre rows are `10, 30, 50, …`, one for each cap.
HAND PROOF. The definitions. FIDELITY. This theorem shows that `PT4.Gf.lay` is the printed list of Section 7: `hp i = P_i = 12 (number of i) + 15`, `sl I t s` is the place of a copy (`P°_j + 3, 15, 19` for a sum equation, `e - 2, e + 2, e + 14` for a square equation, with `P°_j = bk I t`, `e = P°_j + 5`), `E.nt t s` is the name that is copied there, and `vl (fv E v)` gives the column of a code. The two copy caps are `b = false, true` (`ε = 2, 3`). -/
theorem printed_list (v : I → ℝ) :
    (∀ i, let c := fun f : Qc' I K R → ℤ => fun s => vl (fv E v) (f (.inl (i, s)))
      (c (o1 E) .x = hp i - 5 ∧ c (o2 E) .x = hp i + 4 + v i ∧ c (o3 E) .x = hp i - 1 ∧ c o4 .x = hp i + v i) ∧
      (c (o1 E) .y = hp i - 4 ∧ c (o2 E) .y = hp i + 4 + v i ∧ c (o3 E) .y = hp i ∧ c o4 .y = hp i + v i) ∧
      (c (o1 E) .z = hp i - 3 ∧ c (o2 E) .z = hp i + 4 + v i ∧ c (o3 E) .z = hp i + v i ∧ c o4 .z = hp i + 1)) ∧
    (∀ t s b, let i := E.nt t s; let Δ : ℤ := (sl I t s : ℤ) - hp i; let π : ℤ := hp i + Δ / 3 + (if b then 3 else 2)
      vl (fv E v) (o1 E (.inr (.inl (t, s, b)))) = hp i + v i ∧ vl (fv E v) (o2 E (.inr (.inl (t, s, b)))) = π + Δ ∧ vl (fv E v) (o3 E (.inr (.inl (t, s, b)))) = π ∧ vl (fv E v) ((o4 : Qc' I K R → ℤ) (.inr (.inl (t, s, b)))) = sl I t s + v i) ∧
    (∀ k : K, let P : ℝ := bk I (Sum.inl k : K ⊕ R)
      vl (fv E v) (o1 E (.inr (.inr k))) = P + 3 + v (E.c k) ∧ vl (fv E v) (o2 E (.inr (.inr k))) = P + 31 + E.g k ∧ vl (fv E v) (o3 E (.inr (.inr k))) = P + 15 + v (E.a k) ∧ vl (fv E v) ((o4 : Qc' I K R → ℤ) (.inr (.inr k))) = P + 19 + v (E.b k)) ∧
    (∀ q x z, ((lay E N).C (fv E v) (.inl q)).F x z = (x - vl (fv E v) (o1 E q)) * (x - vl (fv E v) (o2 E q)) / ((vl (fv E v) (o3 E q) - vl (fv E v) (o1 E q)) * (vl (fv E v) (o2 E q) - vl (fv E v) (o3 E q))) + (z - (lay E N).T (.inl q)) ^ 2) ∧
    (∀ r : R, let e : ℤ := (lay E N).e r
      e = bk I (Sum.inr r : K ⊕ R) + 5 ∧ vl (fv E v) (2 * e) = e ∧ vl (fv E v) (2 * e + 29) = e + 14 + v (E.w r) ∧ vl (fv E v) (2 * e + 5) = e + 2 + v (E.u r) ∧ vl (fv E v) (2 * e - 3) = e - 2 + v (E.m r)) ∧
    (∀ (r : R) (x z : ℝ), let e : ℤ := (lay E N).e r
      ((lay E N).C (fv E v) (.inr r)).F x z = (x - e) * (x - e - 14 - v (E.w r)) + 1 / 24 * (2 + v (E.u r)) * (12 + v (E.w r) - v (E.u r)) * ((z - (lay E N).T (.inr r)) ^ 2 - 25)) ∧
    ((∀ κ, (lay E N).T κ = 10 + 20 * (lay E N).row κ) ∧ Function.Injective (lay E N).row ∧ ∀ κ, (lay E N).row κ < Fintype.card (Qc' I K R ⊕ R)) := by
  have sx : ∀ r, fv E v ((lay E N).e r - 2) = v (E.m r) := fun r => by
    have := fv_s E v (Sum.inr r : K ⊕ R) .x
    simp only [ES.nt] at this; rw [← this]; congr 1; simp only [lay, sl, PT4.Gf.off]; push_cast; ring
  have sy : ∀ r, fv E v ((lay E N).e r + 2) = v (E.u r) := fun r => by
    have := fv_s E v (Sum.inr r : K ⊕ R) .y
    simp only [ES.nt] at this; rw [← this]; congr 1
  have sz : ∀ r, fv E v ((lay E N).e r + 14) = v (E.w r) := fun r => by
    have := fv_s E v (Sum.inr r : K ⊕ R) .z
    simp only [ES.nt] at this; rw [← this]; congr 1
  refine ⟨fun i => ?_, fun t s b => ?_, fun k => ?_, fun q x z => ?_, fun r => ?_, fun r x z => ?_, fun κ => rfl, fun κ κ' e => ix_inj e, fun κ => ix_lt κ⟩
  · simp only [o1, o2, o3, o4, vl_even, vl_odd, fv_h, fv_h4]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> rfl
  · simp only [o1, o2, o3, o4, vl_even, vl_odd, fv_h, fv_s, cm]
    cases b <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  · simp only [o1, o2, o3, o4, vl_even, vl_odd, fv_s, ES.nt]
    simp only [sl, PT4.Gf.off]; push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
  · exact chord_F _ _ _ _ _ _
  · refine ⟨rfl, vl_even _ _, ?_, ?_, ?_⟩
    · rw [show 2 * (lay E N).e r + 29 = 2 * ((lay E N).e r + 14) + 1 by ring, vl_odd, sz]; push_cast; ring
    · rw [show 2 * (lay E N).e r + 5 = 2 * ((lay E N).e r + 2) + 1 by ring, vl_odd, sy]; push_cast; ring
    · rw [show 2 * (lay E N).e r - 3 = 2 * ((lay E N).e r - 2) + 1 by ring, vl_odd, sx]; push_cast; ring
  · have := sqc_F ((lay E N).e r) (fv E v ((lay E N).e r + 2)) (fv E v ((lay E N).e r + 14)) ((lay E N).T (.inr r)) x z
    rw [sy, sz] at this
    simp only [Dat.C, sy, sz]
    rw [this, kq]; ring

/-- **Lemma 7.1 (signs of the arithmetic), for the printed list.** Let `v` be a solution of the system with the bounds (near). For each cap `κ`, each column (with the name = code `y`) and each row `z`:
1. the sign of the cap at the cell is the same for each other solution `v'`;
2. if the cap is `≤ 0` at the cell, then the column is in `[10, N_1 - 3]` and the row in `[c - 8, c + 8]`, `c` the centre row;
3. a chord cap is 0 exactly at `(ξ_1, c), (ξ_2, c), (ξ_3, c ± 1), (ξ_4, c ± 1)`;
4. a square cap is 0 exactly at `(e, c ± 5), (e + 14 + χ, c ± 5), (e + 2 + ς, c ± 7), (e - 2 + ϱ, c ± 1)`.
HAND PROOF. `PT4.Gf.Dat.code` gives the negative cells and the zeros in codes: for a chord cap the first summand is 0 at `ξ_1, ξ_2`, `-1` at `ξ_3, ξ_4` and more than `-4` everywhere; for a square cap the values at the three columns of the equation are `ϖ((z-c)² - b²)`, `b = 5, 7, 1`, and at the integer columns the first summand is strictly between two consecutive values. The codes do not depend on the solution. The position is `code_range`.
FIDELITY. The printed lemma. The columns are named by codes: `2 m` is the integer column `m`, `2 p + 1` the column at the place `p` (`printed_list` gives the columns and the formulas). The cells are all columns up to `N_1 + 100` and all rows `z ≥ 0`, a superset of the cells. In 4 the codes `2e, 2e+29, 2e+5, 2e-3` are the columns `e, e+14+χ, e+2+ς, e-2+ϱ` by `printed_list`, part 5. -/
theorem arsign_printed (h : E.Ok) (v : I → ℝ) (hv : E.Sl v) (hn : E.Nr v) :
    (∀ v', E.Sl v' → E.Nr v' → ∀ κ y, Cd (lay E N).N1 (lay E N).S y → ∀ z : ℕ,
      SignType.sign (((lay E N).C (fv E v) κ).F (vl (fv E v) y) z) = SignType.sign (((lay E N).C (fv E v') κ).F (vl (fv E v') y) z)) ∧
    (∀ κ y, Cd (lay E N).N1 (lay E N).S y → ∀ z : ℕ, ((lay E N).C (fv E v) κ).F (vl (fv E v) y) z ≤ 0 →
      10 ≤ vl (fv E v) y ∧ vl (fv E v) y ≤ (lay E N).N1 - 3 ∧ (lay E N).T κ - 8 ≤ z ∧ (z : ℤ) ≤ (lay E N).T κ + 8) ∧
    (∀ q y, Cd (lay E N).N1 (lay E N).S y → ∀ z : ℕ, ((lay E N).C (fv E v) (.inl q)).F (vl (fv E v) y) z = 0 ↔
      ((y = o1 E q ∨ y = o2 E q) ∧ (z : ℤ) = (lay E N).T (.inl q)) ∨ ((y = o3 E q ∨ y = o4 q) ∧ ((z : ℤ) = (lay E N).T (.inl q) + 1 ∨ (z : ℤ) = (lay E N).T (.inl q) - 1))) ∧
    ∀ r y, Cd (lay E N).N1 (lay E N).S y → ∀ z : ℕ, ((lay E N).C (fv E v) (.inr r)).F (vl (fv E v) y) z = 0 ↔
      ((y = 2 * (lay E N).e r ∨ y = 2 * (lay E N).e r + 29) ∧ ((z : ℤ) = (lay E N).T (.inr r) + 5 ∨ (z : ℤ) = (lay E N).T (.inr r) - 5)) ∨
      (y = 2 * (lay E N).e r + 5 ∧ ((z : ℤ) = (lay E N).T (.inr r) + 7 ∨ (z : ℤ) = (lay E N).T (.inr r) - 7)) ∨
      (y = 2 * (lay E N).e r - 3 ∧ ((z : ℤ) = (lay E N).T (.inr r) + 1 ∨ (z : ℤ) = (lay E N).T (.inr r) - 1)) := by
  have O := lay_ok E N h
  have co := Dat.code O (lay_val E N h hv hn)
  refine ⟨fun v' hv' hn' κ y hy z => ?_, fun κ y hy z hh => ?_, fun q y hy z => ?_, fun r y hy z => ?_⟩
  · have co' := Dat.code O (lay_val E N h hv' hn')
    exact Base.sgn_ext ((co.neg κ y hy z).trans (co'.neg κ y hy z).symm) ((co.zero κ y hy z).trans (co'.zero κ y hy z).symm)
  · have hh' : (lay E N).H κ y z ∨ (lay E N).Rm κ y z := by
      rcases lt_or_eq_of_le hh with q | q
      · exact .inl ((co.neg κ y hy z).1 q)
      · exact .inr ((co.zero κ y hy z).1 q)
    have b := code_range E N h κ y z hh'
    have m := (vl_mono (fv_fr E hv.bd)).monotone
    have m1 := m b.1
    have m2 := m b.2
    rw [show (20 : ℤ) = 2 * 10 by norm_num, vl_even] at m1
    rw [vl_even] at m2
    push_cast at m1 m2
    exact ⟨m1, m2, hh'.elim Dat.rowH Dat.rowR⟩
  · rw [co.zero _ y hy z]
    show CR (o1 E q) (o2 E q) (o3 E q) (o4 q) _ y z ↔ _
    unfold CR
    rw [and_comm, and_comm (a := (z : ℤ) = _ ∨ _)]
  · rw [co.zero _ y hy z]
    show QR (y - 2 * (lay E N).e r) (z - (lay E N).T (.inr r)) ↔ _
    unfold QR
    generalize (lay E N).T (.inr r) = T
    generalize (lay E N).e r = e
    omega

/-- the family of the printed lists at the solutions `val y` -/
noncomputable def printed {Y : Type} (val : Y → I → ℝ) : Lst where
  Y := Y
  ι := Qc' I K R ⊕ R
  N1 := (lay E N).N1
  M1 := (lay E N).M1
  cL := (lay E N).S.card
  X := fun y => XS (lay E N).S (fv E (val y))
  C := fun y => (lay E N).C (fv E (val y))

/-- HAND PROOF. Lemma 7.1 in codes (`PT4.Gf.Dat.code`), the separation of the bands (`PT4.Gf.Dat.far`) and `PT4.Gf.Dat.sys`. FIDELITY. A help lemma: the printed list has the properties of Section 1. -/
theorem printed_ok (h : E.Ok) {Y : Type} (val : Y → I → ℝ) (hv : ∀ y, E.Sl (val y)) (hn : ∀ y, E.Nr (val y)) : (printed E N val).Ok := by
  have O := lay_ok E N h
  have V := fun y => lay_val E N h (hv y) (hn y)
  have F := fun y => fv_fr E (hv y).bd
  have co := fun y => Dat.code O (V y)
  have fa := Dat.far O
  have en : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
  have nneq : ∀ y, nn (lay E N).N1 (XS (lay E N).S (fv E (val y))) = nc (lay E N).N1 (lay E N).S.card := fun y => by simp only [nn, card_XS (F y)]
  refine ⟨?_, fun y => card_XS (F y) _, fun y => ⟨?_, ?_⟩, fun y => ⟨Dat.sys O (V y), ?_, ?_⟩, fun y y' t ht => cd_eq (F y) (F y') O.slt ht, fun y y' κ t r ht => ?_, fun y κ => ?_, ?_⟩
  · show Finite (Qc' I K R ⊕ R)
    infer_instance
  · show 10 ≤ (lay E N).N1
    omega
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_XS.1 hx
    have f := F y p
    rw [vl_odd]
    obtain ⟨j, rfl⟩ := mem_pl E N hp
    have o := pl_od E N j
    have b : pl j + 10 ≤ (lay E N).N1 := by
      rcases j with ⟨i, b⟩ | ⟨t, s⟩
      · have := hp_lt' i
        cases b <;> simp only [pl] <;> omega
      · have := sl_lt (I := I) t s
        simp only [pl]; omega
    have b' : ((pl j : ℕ) : ℝ) + 10 ≤ (lay E N).N1 := by exact_mod_cast b
    refine ⟨?_, pl j, o.2.1, ?_, ?_⟩
    · show _ < ((lay E N).N1 : ℝ) - 5
      push_cast; linarith [f.2]
    · push_cast; linarith [f.1]
    · push_cast; linarith [f.2]
  · intro i t r ht hh
    have b := fa.box i _ _ (code_hole (F y) O.slt (co y) ht hh)
    show 1 ≤ xi _ ∧ xi _ + 2 ≤ 2 * ((lay E N).N1 : ℤ) ∧ 1 ≤ r ∧ r + 1 ≤ (lay E N).M1
    refine ⟨b.1, b.2.1, by have := b.2.2.1; omega, by have := b.2.2.2; omega⟩
  · intro i j t t' r r' ht ht' hh hh' a b
    exact fa.sep i j _ _ _ _ (code_hole (F y) O.slt (co y) ht hh) (code_hole (F y) O.slt (co y) ht' hh') (by omega) (by omega)
  · have c := col_code (F y) O.slt (t := t) (lt_of_lt_of_eq ht (nneq y).symm)
    have c' := col_code (F y') O.slt (t := t) (lt_of_lt_of_eq ht (nneq y').symm)
    have e := cd_eq (F y) (F y') O.slt (t := t) ht
    have s := (arsign_printed E N h (val y) (hv y) (hn y)).1 (val y') (hv y') (hn y') κ _ c.2 r
    rw [← c.1, e, ← c'.1] at s
    exact s
  · by_contra k
    have s := (arsign_printed E N h (val y) (hv y) (hn y)).2.1 κ 0 (.inl ⟨0, by omega, by norm_num⟩) 0 (by
      rw [show (0 : ℤ) = 2 * 0 by norm_num, vl_even]; push_cast; exact not_lt.1 k)
    have e : vl (fv E (val y)) 0 = 0 := by rw [show (0 : ℤ) = 2 * 0 by norm_num, vl_even]; norm_num
    rw [e] at s; linarith [s.1]
  · show 0 < 20 * _ + 20
    omega

/-- **Lemma 7.3 (facts about the caps), for the printed list.** `val y`, `y ∈ Y`, are solutions of the system with the bounds (near); `B = printed E N val` is the family of the printed lists; `B.xc y` are the columns, `B.zc` the rows, `B.cap y` all caps, `B.Out y` the set 𝓞 of the valid cells (no cap is negative).
(B1) Each column number has one name (code) for all `y`; (S0) and (S1) hold; all caps are positive at the cell (0,0); the signs of the caps, the set 𝓞 and the vertices of `{p ∈ A × B : 𝓒 ≥ 0}` with their lists do not depend on `y`.
(B2) The zeros of the caps are in 𝓞; each row and each column has three cells in 𝓞; the cells of the first and the last row and column are in 𝓞; two cells of 𝓞 are joined by a chain in 𝓞 with a common row or column in each step.
(B3) For each row `j` but the first and the last one there are three columns, no two equal or cyclically consecutive, each with a cap that is 0 at `(i, j ± 1), (i⁺, j ± 1)` and at `(t, j)` for some `t ≠ i, i⁺`; the same with rows and columns exchanged.
(B4) An element of 𝓕 that is 0 at all cells of 𝓞 at which a side (of A or of B) or a cap `a` is 0, is a multiple of `a`.
HAND PROOF. By Lemma 7.1 two caps of the arithmetic are `≤ 0` only in rows with a distance of at least 4, only at columns in `[10, N_1 - 3]` and rows in `[2, M_1 - 22]`. A frame cap that is negative has its column `≥ N_1` or its row `≥ M_1` (`frame_in`). So (S0), (S1) hold and the cell (0,0) is positive. The signs depend only on the names of the columns; the lattice lemma (`st_lattice_same`) gives the vertices. (B2): a zero of a cap is in no hole by (S0). A third cell of a row is in the column `N_1 + 97` or `N_1 + 35`, of a column in the row `M_1 + 97`, `M_1 + 59` or `M_1 + 45`. A chain goes in the row to the first column. (B3): the frame caps of the types (1) and (4).
(B4): for a side three cells of 𝓞 in its first line make the part in the other coordinates constant, one cell in the next line fixes the rest; a cap is known from its zeros (`PT4.Cls.kernel`).
FIDELITY. The printed lemma. It is the statement of `MarkedFacets.st_basefacts` of the release with the cell (0,0) in place of the window, for the printed list. `Y` is any set of solutions with (near), more general than the set `S`. "Names" of the columns: codes, see `arsign_printed`. The vertices: a bijection `e` between the extreme points for `y` and for `y'` such that the same caps and sides are 0. `nxt` is the next column or row, in cyclic order; `cel x z σ` is the point of the cell; `E4 →ᵃ[ℝ] ℝ` is the space 𝓕. -/
theorem basefacts_printed (h : E.Ok) {Y : Type} (val : Y → I → ℝ) (hv : ∀ y, E.Sl (val y)) (hn : ∀ y, E.Nr (val y)) :
    let B := printed E N val
    -- (B1)
    ((∀ (_y : B.Y) (t : Fin B.nC), ∃! c : ℤ, Cd B.N1 (lay E N).S c ∧ ∀ y' : Y, B.xc y' t = vl (fv E (val y')) c) ∧
      (∀ y : B.Y, S0 (B.xc y) B.zc (B.cap y) ∧ S1 (B.xc y) B.zc (B.cap y) ∧ ∀ (h0 : 0 < B.nC) (h0' : 0 < mm B.M1) (κ : B.Cp), 0 < B.cap y κ (cel (B.xc y) B.zc (⟨0, h0⟩, ⟨0, h0'⟩))) ∧
      ∀ y y' : B.Y, sgn (B.xc y) B.zc (B.cap y) = sgn (B.xc y') B.zc (B.cap y') ∧ B.Out y = B.Out y' ∧
        ∃ e : Set.extremePoints ℝ (Qp (B.xc y) B.zc (B.cap y)) ≃ Set.extremePoints ℝ (Qp (B.xc y') B.zc (B.cap y')), ∀ p, (∀ κ, B.cap y κ p.1 = 0 ↔ B.cap y' κ (e p).1 = 0) ∧
          (∀ t, colSide (B.xc y) t p.1 = 0 ↔ colSide (B.xc y') t (e p).1 = 0) ∧ ∀ r, rowSide B.zc r p.1 = 0 ↔ rowSide B.zc r (e p).1 = 0) ∧
    -- (B2)
    (∀ y : B.Y, (∀ κ σ, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → σ ∈ B.Out y) ∧
      (∀ r, ∃ t1 t2 t3 : Fin B.nC, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (t1, r) ∈ B.Out y ∧ (t2, r) ∈ B.Out y ∧ (t3, r) ∈ B.Out y) ∧
      (∀ t, ∃ r1 r2 r3 : Fin (mm B.M1), r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ (t, r1) ∈ B.Out y ∧ (t, r2) ∈ B.Out y ∧ (t, r3) ∈ B.Out y) ∧
      (∀ σ : Cell B.nC (mm B.M1), σ.1.1 = 0 ∨ σ.1.1 + 1 = B.nC ∨ σ.2.1 = 0 ∨ σ.2.1 + 1 = mm B.M1 → σ ∈ B.Out y) ∧
      ∀ σ ∈ B.Out y, ∀ σ' ∈ B.Out y, Relation.ReflTransGen (fun a b => a ∈ B.Out y ∧ b ∈ B.Out y ∧ (a.1 = b.1 ∨ a.2 = b.2)) σ σ') ∧
    -- (B3)
    (∀ y : B.Y, (∀ (j : ℕ) (h0 : 1 ≤ j) (h1 : j + 1 < mm B.M1), ∃ i : Fin 3 → Fin B.nC, (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
        B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (i s, ⟨j + 1, h1⟩)) = 0 ∧
        B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j - 1, by omega⟩)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (nxt (i s), ⟨j + 1, h1⟩)) = 0 ∧
        ∃ t, t ≠ i s ∧ t ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (t, ⟨j, by omega⟩)) = 0) ∧
      ∀ (t : ℕ) (h0 : 1 ≤ t) (h1 : t + 1 < B.nC), ∃ i : Fin 3 → Fin (mm B.M1), (∀ s s', s ≠ s' → i s ≠ i s' ∧ i s' ≠ nxt (i s)) ∧ ∀ s, ∃ κ : B.Cp,
        B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, i s)) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, i s)) = 0 ∧
        B.cap y κ (cel (B.xc y) B.zc (⟨t - 1, by omega⟩, nxt (i s))) = 0 ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t + 1, h1⟩, nxt (i s))) = 0 ∧
        ∃ r, r ≠ i s ∧ r ≠ nxt (i s) ∧ B.cap y κ (cel (B.xc y) B.zc (⟨t, by omega⟩, r)) = 0) ∧
    -- (B4)
    ∀ (y : B.Y) (f : E4 →ᵃ[ℝ] ℝ), (∀ t, (∀ σ ∈ B.Out y, colSide (B.xc y) t (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • colSide (B.xc y) t) ∧
      (∀ r, (∀ σ ∈ B.Out y, rowSide B.zc r (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • rowSide B.zc r) ∧
      ∀ κ, (∀ σ ∈ B.Out y, B.cap y κ (cel (B.xc y) B.zc σ) = 0 → f (cel (B.xc y) B.zc σ) = 0) → ∃ k : ℝ, f = k • B.cap y κ := by
  intro B
  have O : B.Ok := printed_ok E N h val hv hn
  have L := lay_ok E N h
  have F := fun y => fv_fr E (hv y).bd
  have := Lst.finCp O
  have n3 : 3 ≤ B.nC := by have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
                           omega
  have m3 : 3 ≤ mm B.M1 := by simp only [mm]; omega
  refine ⟨⟨fun y t => ?_, fun y => ⟨(Lst.S_all O y).1, (Lst.S_all O y).2.1, fun h0 h0' κ => Lst.zero_pos O y κ h0 h0'⟩, fun y y' => ⟨Lst.sgn_eq O y y', Lst.out_eq O y y', ?_⟩⟩,
    fun y => ⟨Lst.rim_out O y, Lst.row3 O y, Lst.col3 O y, Lst.border_out O y, ?_⟩,
    fun y => ⟨Lst.three_rows O y, Lst.three_cols O y⟩, fun y f => ⟨fun t => Lst.ker_col O y t f, fun r => Lst.ker_row O y r f, fun κ => Lst.ker_cap O y κ f⟩⟩
  · have c := fun y' : Y => col_code (F y') L.slt (t := t.1) (Lst.lt_nn O y' t)
    refine ⟨_, ⟨(c y).2, fun y' => ?_⟩, fun c' hc' => ?_⟩
    · have e := cd_eq (F y) (F y') L.slt (t := t.1) t.2
      rw [e]; exact (c y').1
    · exact (vl_mono (F y)).injective ((hc'.2 y).symm.trans (c y).1)
  · exact st_lattice_same n3 m3 (Lst.xc_mono O y) Lst.zc_mono (Lst.xc_mono O y') Lst.zc_mono (Lst.S_all O y).1 (Lst.S_all O y).2.1 (Lst.S_all O y').1 (Lst.S_all O y').2.1 (Lst.sgn_eq O y y')
  · intro σ h σ' h'
    have b : ∀ r : Fin (mm B.M1), ((⟨0, by omega⟩ : Fin B.nC), r) ∈ B.Out y := fun r => Lst.border_out O y _ (Or.inl rfl)
    exact (((Relation.ReflTransGen.single ⟨h, b σ.2, Or.inr rfl⟩).tail ⟨b σ.2, b σ'.2, Or.inl rfl⟩).tail ⟨b σ'.2, h', Or.inr rfl⟩)

/-! ## 4. Reading off the point -/

/-- **Lemma 9.1 (reading off), for the printed list.** Let `y` be a parameter and `i` a name of the system.
1. The columns with the numbers `0, 1, 2, 3` are the integers `0, 1, 2, 3`, some column number `t` is the column `z = P_i + x_i(y)`, and the cells `(z, 0)` and `(3, 0)` are valid.
2. The number `τ` of a matrix does not change if its rows and columns are multiplied by positive factors.
3. Let `m` be a matrix with rows for the elements of 𝓛 and columns for the cells, equal to `M(a, σ) = a(σ)` up to positive factors `ρ a`, `s σ` of rows and columns. Let `v_0`, `v_1` be the sides that are 0 at the columns `0, 1` and at the columns `1, 2`. Then `3 τ(m) - 1 > 0` and `x_i(y) = 6 τ(m) / (3 τ(m) - 1) - P_i`.
HAND PROOF. All places are at least 15, so the first five columns are `0, …, 4`. The side `v_t` is `(x - x_t)(x - x_(t+1))` at the column `x`, in each row. So the four entries are `z(z-1)`, `(z-1)(z-2)` at `z`, and `6`, `2` at 3, and `reading_off` gives the formula. The cells of the row 0 are valid by (B2).
FIDELITY. The printed lemma; no value of a matrix entry is a hypothesis. The form of the facet of a valid cell is a positive multiple of the evaluation at the cell, which is the factor `s`. `val y i = x_i(y)`, `hp i = P_i`, and `colSide (B.xc y) 0`, `colSide (B.xc y) 1` are the elements `v_0`, `v_1` of 𝓕. -/
theorem readoff_printed (h : E.Ok) {Y : Type} (val : Y → I → ℝ) (hv : ∀ y, E.Sl (val y)) (hn : ∀ y, E.Nr (val y)) (y : Y) (i : I) :
    let B := printed E N val
    ∃ (n4 : 4 ≤ B.nC) (m1 : 0 < mm B.M1) (t : Fin B.nC),
      ((∀ k : Fin 4, B.xc y (Fin.castLE n4 k) = (k : ℕ)) ∧ B.xc y t = hp i + val y i ∧ (t, (⟨0, m1⟩ : Fin (mm B.M1))) ∈ B.Out y ∧ (Fin.castLE n4 3, (⟨0, m1⟩ : Fin (mm B.M1))) ∈ B.Out y) ∧
      (∀ (m : (E4 →ᵃ[ℝ] ℝ) → Cell B.nC (mm B.M1) → ℝ) (r : (E4 →ᵃ[ℝ] ℝ) → ℝ) (s : Cell B.nC (mm B.M1) → ℝ), (∀ a, 0 < r a) → (∀ b, 0 < s b) → ∀ v0 v1 g g3,
        tau (fun a b => r a * m a b * s b) v0 v1 g g3 = tau m v0 v1 g g3) ∧
      ∀ (m : (E4 →ᵃ[ℝ] ℝ) → Cell B.nC (mm B.M1) → ℝ) (r : (E4 →ᵃ[ℝ] ℝ) → ℝ) (s : Cell B.nC (mm B.M1) → ℝ), (∀ a, 0 < r a) → (∀ b, 0 < s b) →
        (∀ a σ, m a σ = r a * a (cel (B.xc y) B.zc σ) * s σ) →
        let τ := tau m (colSide (B.xc y) (Fin.castLE n4 0)) (colSide (B.xc y) (Fin.castLE n4 1)) (t, ⟨0, m1⟩) (Fin.castLE n4 3, ⟨0, m1⟩)
        0 < 3 * τ - 1 ∧ val y i = 6 * τ / (3 * τ - 1) - hp i := by
  intro B
  have O : B.Ok := printed_ok E N h val hv hn
  have L := lay_ok E N h
  have F := fv_fr E (hv y).bd
  have n : B.nC = B.N1 + B.cL + 100 + 1 := rfl
  have n4 : 4 ≤ B.nC := by omega
  have m1 : 0 < mm B.M1 := by simp only [mm]; omega
  have big : ∀ x ∈ B.X y, (4 : ℝ) < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_XS.1 hx
    obtain ⟨j, rfl⟩ := mem_pl E N hp
    have o := (pl_od E N j).1
    have o' : (4 : ℝ) ≤ (pl j : ℕ) := by exact_mod_cast o
    rw [vl_odd]; push_cast; linarith [(F (pl j)).1]
  have sm : ∀ t : ℕ, t ≤ 4 → col B.N1 (B.X y) t = t := PT4.Eng.small_of_big (O.fr y).good big
  obtain ⟨t, ht, e, -⟩ := code_surj F L.slt (y := 2 * (hp i : ℤ) + 1) (.inr ⟨hp i, pl_mem E N (.inl (i, false)), rfl⟩)
  have ht' : t < B.nC := by
    have q : t < B.N1 + (B.X y).card + 100 + 1 := ht
    rw [O.card y] at q; exact q
  rw [vl_odd, fv_h] at e
  have e' : B.xc y ⟨t, ht'⟩ = hp i + val y i := by show col _ _ t = _; rw [show col B.N1 (B.X y) t = _ from e]; push_cast; rfl
  have c4 : ∀ k : Fin 4, B.xc y (Fin.castLE n4 k) = (k : ℕ) := fun k => sm k.1 (by omega)
  refine ⟨n4, m1, ⟨t, ht'⟩, ⟨c4, e', Lst.border_out O y _ (.inr (.inr (.inl rfl))), Lst.border_out O y _ (.inr (.inr (.inl rfl)))⟩, fun m r s hr hs v0 v1 g g3 => (reading_off v0 v1 g g3).1 m r s hr hs, fun m r s hr hs hm => ?_⟩
  have sd : ∀ (k : ℕ) (hk : k + 1 < 4) (σ : Cell B.nC (mm B.M1)), colSide (B.xc y) (Fin.castLE n4 ⟨k, by omega⟩) (cel (B.xc y) B.zc σ) = (B.xc y σ.1 - k) * (B.xc y σ.1 - (k + 1)) := by
    intro k hk σ
    have x0 := c4 ⟨k, by omega⟩
    have x1 := c4 ⟨k + 1, hk⟩
    have nx : nxt (Fin.castLE n4 ⟨k, by omega⟩) = Fin.castLE n4 ⟨k + 1, hk⟩ := Fin.ext (by
      rw [nxt_val]; exact ite_eq_left (show k + 1 < B.nC by omega))
    show side (B.xc y) _ (PL.M1.pt (B.xc y σ.1)) = _
    rw [side_pt, ite_eq_left (show (Fin.castLE n4 ⟨k, by omega⟩ : Fin B.nC).1 + 1 < B.nC by show k + 1 < B.nC; omega), nx, x0, x1]
    push_cast; ring
  have P2 : (2 : ℝ) < hp i + val y i := by
    have b2 : 15 ≤ hp i := by unfold hp; omega
    have b2' : (15 : ℝ) ≤ hp i := by exact_mod_cast b2
    linarith [((hv y).bd i).1]
  refine (reading_off _ _ _ _).2 m (hp i) (val y i) (r (colSide (B.xc y) (Fin.castLE n4 0))) (r (colSide (B.xc y) (Fin.castLE n4 1))) (s (⟨t, ht'⟩, ⟨0, m1⟩)) (s (Fin.castLE n4 3, ⟨0, m1⟩)) P2 (hr _) (hr _) (hs _) (hs _) ?_ ?_ ?_ ?_
  · rw [hm]; have := sd 0 (by norm_num) (⟨t, ht'⟩, ⟨0, m1⟩)
    rw [show (0 : Fin 4) = ⟨0, by omega⟩ from rfl, this, e']; push_cast; ring
  · rw [hm]; have := sd 1 (by norm_num) (⟨t, ht'⟩, ⟨0, m1⟩)
    rw [show (1 : Fin 4) = ⟨1, by omega⟩ from rfl, this, e']; push_cast; ring
  · rw [hm]; have := sd 0 (by norm_num) (Fin.castLE n4 3, ⟨0, m1⟩)
    rw [show (0 : Fin 4) = ⟨0, by omega⟩ from rfl, this, c4 3]; norm_num
  · rw [hm]; have := sd 1 (by norm_num) (Fin.castLE n4 3, ⟨0, m1⟩)
    rw [show (1 : Fin 4) = ⟨1, by omega⟩ from rfl, this, c4 3]; norm_num

end

end MarkedFacets.ShortPaper
