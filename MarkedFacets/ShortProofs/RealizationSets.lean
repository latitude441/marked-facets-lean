/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.ShapeSets
public import Library.MarkedFacetSteps.MarkedFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Statement. d ≥ 4, G_1, …, G_m are polytopes of dimension less than d, and X is a set of lists of realization classes. Some d-polytope P with pairwise
disjoint marked faces of these types has exactly the lists in X as the lists of shapes of its marked faces, if and only if X is not empty and the set
X~ of all lists of realizations with classes in X is semialgebraic.

First direction. Let P be given. Theorem B(ii) gives a basic set S, regular in P's realization space, and regular families F_(j,y), y ∈ S, such that
the shapes that occur are those of the lists (F_(j,y))_j. So X~ is the projective saturation: the set of all w for which there are y ∈ S, invertible
matrices A_j of size dim G_j + 1 and numbers c_(ja) > 0 with A_j (F_(j,y))_a^ = c_(ja) w_(j,a)^ for all j and a, where ^ adds a coordinate 1. Indeed
the parameter map is onto, and the A_j identify the cones over the lists and keep the names of the faces. As the families are regular, this is a
first-order formula over the rationals, so X~ is semialgebraic by Tarski and Seidenberg. It is not empty, because P itself is a realization.

Second direction. Let X be non-empty and X~ semialgebraic. The set X~ is a union B_1 ∪ … ∪ B_k of basic sets with rational coefficients. Take one more
coordinate x with the equation ∏ (x - i) = 0, i = 1, …, k, and let λ_i be the Lagrange polynomial with λ_i(i) = 1 and λ_i(i') = 0 for the other i'.
Replace each condition of B_i: the equation g(z) = 0 by λ_i(x) g(z) = 0, and the inequality h(z) > 0 by 1 + λ_i(x) (h(z) - 1) > 0. At x = i' ≠ i the
new conditions of B_i hold for all z, and at x = i they are the old ones. So the set S of all solutions is the disjoint union of the {i} × B_i, and it
is one basic set. The projection (x, z) ↦ z is regular and maps S onto X~. Theorem B(i) applied to this family gives P.

=== STATEMENTS
* corollary_sets : for d ≥ 4, for any finite list of polytopes G_j in R^(r_j) with r_j < d and any set X of lists of classes: there are a polytope P
  in R^d with a finite vertex list and pairwise disjoint vertex lists e_j (`Apart`) such that in every realization of P each e_j is a face
  projectively equivalent to a realization of G_j, and the set of the lists of classes that occur is X, if and only if X is non-empty and `SemiAlgA
  (Lists X)`. This is the statement of the paper. `Lists X` is the set of all lists of realizations with classes in X, as points of one space of
  coordinates. `SemiAlgA` is semialgebraic with real algebraic coefficients; the library proves that these are the same sets as with rational
  coefficients, and this is the only difference in form. Used from the library: Theorem B, which the paper's corollary cites also, the theorem of
  Tarski and Seidenberg, and the change of coefficients. No hypothesis is added.
-/

open MvPolynomial Module
open PL4S
open PT4.G PT4.Sa PT4.GConv
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

namespace MarkedFacetsShort.RealizationSets

section selector

variable {ν : Type} {k : ℕ}

/-- the Lagrange polynomial `λ_i(x)` of the places `1, …, k`, in the selector coordinate `none` -/
noncomputable def lam (i : Fin k) : MvPolynomial (Option ν) ℚ := ∏ l ∈ Finset.univ.erase i, (C (((i : ℕ) : ℚ) - (l : ℕ))⁻¹ * (X none - C (((l : ℕ) : ℚ) + 1)))

theorem lam_ev (x : Option ν → ℝ) (i j : Fin k) (h : x none = (j : ℕ) + 1) : aeval x (lam (ν := ν) i) = if i = j then (1 : ℝ) else 0 := by
  unfold lam
  rw [map_prod]
  split_ifs with e
  · subst e
    refine Finset.prod_eq_one fun l hl => ?_
    have : ((i : ℕ) : ℝ) - (l : ℕ) ≠ 0 := sub_ne_zero.2 fun q => (Finset.mem_erase.1 hl).1 (Fin.ext (by exact_mod_cast q.symm))
    simp only [map_mul, map_sub, aeval_C, aeval_X, h]
    push_cast [eq_ratCast]
    rw [show ((i : ℕ) : ℝ) + 1 - ((l : ℕ) + 1) = (i : ℕ) - (l : ℕ) by ring, inv_mul_cancel₀ this]
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm e, Finset.mem_univ j⟩) (by simp [h])

/-- `⋃ {i} × B_i` is basic: on `∏ (x - i) = 0` replace `g = 0` by `λ_i(x) g = 0` and `h > 0` by `1 + λ_i(x) (h - 1) > 0` -/
theorem select (B : Fin k → Set (ν → ℝ)) (hB : ∀ i, PT4.G.Basic (B i)) : PT4.G.Basic {x : Option ν → ℝ | ∃ i : Fin k, x none = (i : ℕ) + 1 ∧ (fun j => x (some j)) ∈ B i} := by
  classical
  choose E P hEP using hB
  have eU : ∀ (x : Option ν → ℝ) (f : MvPolynomial ν ℚ), aeval x (rename some f) = aeval (fun i => x (some i)) f := fun x f => by rw [aeval_rename]; rfl
  refine ⟨insert (∏ i : Fin k, (X none - C (((i : ℕ) : ℚ) + 1))) (Finset.univ.biUnion fun i => (E i).image fun g => lam i * rename some g), Finset.univ.biUnion fun i => (P i).image fun h => 1 + lam i * (rename some h - 1), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, forall_exists_index, and_imp]
  have sel : ∀ j : Fin k, x none = (j : ℕ) + 1 → (((∀ (q : MvPolynomial (Option ν) ℚ) (i : Fin k), ∀ g ∈ E i, lam i * rename some g = q → aeval x q = 0) ∧ ∀ (q : MvPolynomial (Option ν) ℚ) (i : Fin k), ∀ g ∈ P i, 1 + lam i * (rename some g - 1) = q → 0 < aeval x q) ↔
      x none = (j : ℕ) + 1 ∧ (fun l => x (some l)) ∈ B j) := fun j hj => by
    rw [hEP j]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hj, fun g hg => ?_, fun g hg => ?_⟩
      · have := h1 _ j g hg rfl
        rwa [map_mul, lam_ev x j j hj, ite_eq_left rfl, one_mul, eU] at this
      · have := h2 _ j g hg rfl
        rw [map_add, map_mul, map_sub, map_one, lam_ev x j j hj, ite_eq_left rfl, one_mul, eU] at this
        linarith
    · rintro ⟨-, h1, h2⟩
      refine ⟨?_, ?_⟩
      · rintro _ i g hg rfl
        rw [map_mul, lam_ev x i j hj, eU]
        split_ifs with e
        · subst e; rw [h1 g hg, mul_zero]
        · exact zero_mul _
      · rintro _ i g hg rfl
        rw [map_add, map_mul, map_sub, map_one, lam_ev x i j hj, eU]
        split_ifs with e
        · subst e; linarith [h2 g hg]
        · simp
  constructor
  · rintro ⟨j, hj, hx⟩
    obtain ⟨a, b⟩ := (sel j hj).2 ⟨hj, hx⟩
    refine ⟨⟨?_, a⟩, b⟩
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · rintro ⟨⟨h0, a⟩, b⟩
    rw [map_prod] at h0
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 h0
    have hj : x none = (j : ℕ) + 1 := by simpa [sub_eq_zero] using hj
    exact ⟨j, (sel j hj).1 ⟨a, b⟩⟩

end selector

/-- main statement; the hand proof and the fidelity statement are at the head of the file -/
theorem corollary_sets (d : ℕ) (hd : 4 ≤ d) (m : ℕ) (I : Fin m → Type) [∀ j, Finite (I j)] (r : Fin m → ℕ) (hr : ∀ j, r j < d) (G : ∀ j, I j → Fin (r j) → ℝ) (hG : ∀ j, IsPolytope (G j)) (X : Set (∀ j, Cls (G j))) :
    (∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope P ∧ Apart e ∧ (∀ (w : Real P) j, ∃ G' : Real (G j), FaceAs G'.1 w.1 (e j)) ∧
      {c | ∃ w : Real P, ∀ j, ∃ G' : Real (G j), cl G' = c j ∧ FaceAs G'.1 w.1 (e j)} = X) ↔ X.Nonempty ∧ SemiAlgA (Lists X) := by
  classical
  obtain ⟨T1, T2⟩ := PL4F.theorem_B.1 d hd
  rw [semiAlgA_iff]
  constructor
  · -- the projective saturation
    rintro ⟨V, fV, P, e, hP, -, hf, rfl⟩
    obtain ⟨n, S, F, Θ, hS, ne, Fr, -, hΘ⟩ := T2 m I r G hG V P e hP (hf (base hP))
    obtain ⟨y0, hy0⟩ := ne
    obtain ⟨w0, hw0⟩ := cl_surj (Θ.symm ⟨y0, hy0⟩)
    refine ⟨⟨fun j => cl (F j (Θ (cl w0))), w0, fun j => ⟨_, rfl, hΘ w0 j⟩⟩, ?_⟩
    have sat := sat_sa (range_reg (Basic.sa hS) (fun y (p : Σ j, I j × Fin (r j)) => (F p.1 y).1 p.2.1 p.2.2) fun p => Fr p.1 p.2.1 p.2.2)
    convert sat using 1
    ext z
    constructor
    · rintro ⟨w, ⟨u, hu⟩, hz⟩
      refine ⟨_, ⟨Θ (cl u), rfl⟩, fun j => ?_⟩
      obtain ⟨G1, e1, h1⟩ := hu j
      have q : (w j).1 = pts fun p => z ⟨j, p⟩ := funext fun i => funext fun a => hz j i a
      rw [← q]
      exact (hΘ u j).unique (h1.source (cl_eq.1 e1.symm)) (F j _).2.1 (w j).2.1
    · rintro ⟨_, ⟨y, rfl⟩, h⟩
      have h : ∀ j, IsProjIso (F j y).1 (pts fun p => z ⟨j, p⟩) (Equiv.refl (I j)) := h
      obtain ⟨u, hu⟩ := cl_surj (Θ.symm y)
      refine ⟨fun j => ⟨pts fun p => z ⟨j, p⟩, PT4.GConv.proj_poly (F j y).2.1 (h j), by simpa using comb_trans (F j y).2.2 (proj_comb (h j))⟩, ⟨u, fun j => ⟨_, rfl, ?_⟩⟩, fun j i a => rfl⟩
      have := hΘ u j
      rw [hu, Θ.apply_symm_apply] at this
      exact this.source (by simpa using proj_symm (h j))
  · -- the selector
    rintro ⟨⟨c0, hc0⟩, 𝓕, hfin, hB, hU⟩
    obtain ⟨k, B, -, rfl⟩ := hfin.fin_param
    have hS := select B fun i => hB _ ⟨i, rfl⟩
    have mem : ∀ z, z ∈ PL4S.Lists X ↔ ∃ i, z ∈ B i := fun z => by rw [hU]; simp
    obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin (Option (Σ j, I j × Fin (r j)))
    set S : Set (Option (Σ j, I j × Fin (r j)) → ℝ) := {x | ∃ i : Fin k, x none = (i : ℕ) + 1 ∧ (fun j => x (some j)) ∈ B i} with hSdef
    have lift : ∀ w : ∀ j, Real (G j), (fun j => cl (w j)) ∈ X → ∃ y : PL4F.rn ε S, ∀ j i a, y.1 (ε (some ⟨j, i, a⟩)) = (w j).1 i a := fun w hw => by
      obtain ⟨i, hi⟩ := (mem fun p => (w p.1).1 p.2.1 p.2.2).1 ⟨w, hw, fun j i a => rfl⟩
      refine ⟨PL4F.rnH ε S ⟨fun o => o.elim ((i : ℕ) + 1 : ℝ) fun p => (w p.1).1 p.2.1 p.2.2, i, rfl, hi⟩, fun j i a => ?_⟩
      show (Option.elim (ε.symm (ε _)) _ _ : ℝ) = _
      rw [ε.symm_apply_apply]; rfl
    have proj : ∀ y : PL4F.rn ε S, ∃ w : ∀ j, Real (G j), (fun j => cl (w j)) ∈ X ∧ ∀ j i a, (w j).1 i a = y.1 (ε (some ⟨j, i, a⟩)) := fun y => by
      obtain ⟨i, -, hi⟩ := y.2
      exact (mem _).2 ⟨i, hi⟩
    choose W hW hW' using proj
    choose G0 hG0 using fun j => cl_surj (c0 j)
    obtain ⟨y0, -⟩ := lift G0 (by rw [funext hG0]; exact hc0)
    obtain ⟨V, fV, P, e, Θ, hP, -, ap, -, hΘ⟩ := T1 m I r G hr hG n (PL4F.rn ε S) (PL4F.rn_basic ε hS) ⟨y0.1, y0.2⟩ (fun j y => W y j)
      (fun j i a => ⟨MvPolynomial.X (ε (some ⟨j, i, a⟩)), 1, fun y => ⟨by simp, (hW' y j i a).trans (by simp)⟩⟩) 0
    refine ⟨V, fV, P, e, hP, ap, fun w j => ⟨_, hΘ w j⟩, ?_⟩
    ext c
    constructor
    · rintro ⟨w, hw⟩
      have : c = fun j => cl (W (Θ (cl w)) j) := funext fun j => by
        obtain ⟨G1, h3, h4⟩ := hw j
        rw [← h3]; exact cl_eq.2 (h4.unique (hΘ w j) G1.2.1 (W _ j).2.1)
      rw [this]; exact hW _
    · intro hc
      choose g hg using fun j => cl_surj (c j)
      obtain ⟨y, hy⟩ := lift g (by rw [funext hg]; exact hc)
      obtain ⟨w, hw⟩ := cl_surj (Θ.symm y)
      refine ⟨w, fun j => ⟨g j, hg j, ?_⟩⟩
      have := hΘ w j
      rw [hw, Θ.apply_symm_apply] at this
      rwa [show (g j).1 = (W y j).1 from funext fun i => funext fun a => by rw [hW', hy]]

end MarkedFacetsShort.RealizationSets
