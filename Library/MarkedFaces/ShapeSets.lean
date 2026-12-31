/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFaces.NumberFields

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Which sets of shapes of marked faces occur (Corollary B).
"Only if": `list_only` (every dimension). "If": let Z be the set of all lists of realizations with classes in X; it is semialgebraic over Q, so a basic set T in one more variable t (a natural number on T) projects onto it, one t for each piece. The other coordinates are a regular family on T. `PT4.Ns.faces_nosym` gives v with classes = T, no symmetry, more than N vertices, and marked faces of these shapes. So the lists of shapes of v are the lists of classes in X. Fields: if each c_j has a representative G_j over L, the point of T over (G_j) has all coordinates in L, t is a natural number, and the class at this point is over L.

Notes on the statements. `JShapes`, `FullL`, `SemiAlg` are the names. The field clause is for all subfields L of R at once. No cited theorem.

=== STATEMENTS
* shape_sets : The statement is one theorem, `shape_sets`. A d-POLYTOPE is given by the finite list of its vertices in R^d (convex position, affine span R^d, each vertex listed once); the vertices have names. A FACE is the set of the names of the vertices where an affine function that is >= 0 on all vertices is 0. A REALIZATION of v is any d-polytope in R^d with the same names and the same faces as v. CLASS WITH NAMES: two realizations are in one class if a linear bijection of R x R^d carries each vector (1, vertex) to a positive multiple of the vector (1, vertex) with the same name. PROJECTIVELY EQUIVALENT, WITH NAMES: in one class with names. MARKED FACE of w: a list e of different names, one for each vertex of a given r-polytope G, such that these names are the names of a face of w. It has the SHAPE G if an injective linear map R x R^r -> R x R^d carries each (1, vertex i of G) to a positive multiple of (1, vertex e(i) of w). NO SYMMETRY: each bijection of the names that carries faces to faces, in both directions, is the identity. A class with names is OVER a subfield L of R if it has a realization with all coordinates in L. BASIC SET: the set of the real points in R^n (n finite) where finitely many polynomials with rational coefficients are 0 and finitely many are > 0. SEMIALGEBRAIC over Q: a union of finitely many basic sets. Statement B: Let d >= 4. Let J be a finite set and for each j in J let g_j be a polytope of dimension r_j < d. Let X be a set of lists (c_j), j in J, where c_j is a class with names of g_j. For a d-polytope v with marked faces e_j let Sh(v, e) be the set of the lists (c_j) for which there is a realization w of v such that, for each j, the marked face e_j of w has a shape in the class c_j. Then the following three are equivalent. (a) There are a d-polytope v and pairwise disjoint marked faces e_j that have, in every realization of v, a shape that is a realization of g_j, with Sh(v, e) = X. (b) For each N there are v and e_j as in (a), where v has more than N vertices and no symmetry, and moreover for each subfield L of R and each list (c_j) in X: all c_j are over L if and only if there is a realization w of v with all coordinates in L in which each e_j has a shape in the class c_j. (c) X is not empty, and the set of all lists (w_j) of realizations w_j of g_j for which the list of the classes of the w_j is in X, taken as a set of points of R^n (all coordinates of all w_j), is semialgebraic over Q. Read with care: - r_j can be 0. J can be empty. - In (b) one v serves for all subfields L; v can depend on N. - The Lean text has two equivalences: (a) with (c), and (b) with (c).
-/

/-! # Marked faces: shape sets

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module PT4.G

namespace PT4.Cor

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Sa (SemiAlg FullL)

open PT4.Fd (JShapes)

section

variable {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)] {r : J → ℕ}

/-- X is the set of the lists of shapes of disjoint marked faces of one d-polytope, over all realizations -/
def ShapesOccur (d : ℕ) (g : ∀ j, I j → Fin (r j) → ℝ) (X : Set (∀ j, Cls (g j))) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope v ∧ Apart e ∧ (∀ (w : Real v) j, ∃ G : Real (g j), FaceAs G.1 w.1 (e j)) ∧ JShapes g v e = X

/-- the same with more than N vertices, without a symmetry, and with the fields -/
def ShapesOccurBig (d : ℕ) (g : ∀ j, I j → Fin (r j) → ℝ) (X : Set (∀ j, Cls (g j))) (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : ∀ j, I j → V), N < Fintype.card V ∧ IsPolytope v ∧ NoSym v ∧ Apart e ∧ (∀ (w : Real v) j, ∃ G : Real (g j), FaceAs G.1 w.1 (e j)) ∧ JShapes g v e = X ∧
    ∀ (L : Subfield ℝ), ∀ c ∈ X, (∀ j, Over (c j) L) ↔ ∃ w : Real v, (∀ j, ∃ G : Real (g j), cl G = c j ∧ FaceAs G.1 w.1 (e j)) ∧ ∀ x a, w.1 x a ∈ L

/-- "if" -/
theorem shapes_big {d : ℕ} (hd : 4 ≤ d) (hr : ∀ j, r j < d) (g : ∀ j, I j → Fin (r j) → ℝ) (hg : ∀ j, IsPolytope (g j)) (X : Set (∀ j, Cls (g j))) (hne : X.Nonempty) (hX : SemiAlg (FullL X)) (N : ℕ) : ShapesOccurBig d g X N := by
  classical
  obtain ⟨T, hT, h1, h2⟩ := PT4.Fc.Fac.sa_tag hX
  have hF : ∀ y : T, ∃ w : ∀ j, Real (g j), (fun j => cl (w j)) ∈ X ∧ ∀ j, (w j).1 = fun i a => y.1 (some ⟨j, i, a⟩) := fun y => h1 y.1 y.2
  have back : ∀ G : ∀ j, Real (g j), (fun j => cl (G j)) ∈ X → ∃ y : T, (∀ j, (fun i a => y.1 (some ⟨j, i, a⟩)) = (G j).1) ∧ ∃ n : ℕ, y.1 none = n := fun G hG => by
    obtain ⟨y, hy, e1, e2⟩ := h2 (fun p => (G p.1).1 p.2.1 p.2.2) ⟨G, hG, fun j => rfl⟩
    exact ⟨⟨y, hy⟩, fun j => funext fun i => funext fun a => e1 ⟨j, i, a⟩, e2⟩
  choose W hW hW' using hF
  obtain ⟨c0, hc0⟩ := hne
  choose G0 hG0 using fun j => cl_surj (c0 j)
  obtain ⟨y0, -⟩ := back G0 (by rw [funext hG0]; exact hc0)
  obtain ⟨V, fV, v, e, Th, -, b1, b2, b3, ⟨-, b4, b5⟩, b6, -, -⟩ := PT4.Ns.faces_nosym.1 d hd J I r g hr hg _ T (fun j y => W y j) hT ⟨y0.1, y0.2⟩
    (fun j i a => ⟨MvPolynomial.X (some ⟨j, i, a⟩), 1, fun y => ⟨by simp, (congrFun (congrFun (hW' y j) i) a).trans (by simp)⟩⟩) N
  -- the realizations with a prescribed list
  have take : ∀ G : ∀ j, Real (g j), (fun j => cl (G j)) ∈ X → ∃ y : T, (∀ j i a, y.1 (some ⟨j, i, a⟩) = (G j).1 i a) ∧ (∃ n : ℕ, y.1 none = n) ∧ ∀ w : Real v, cl w = Th.symm y → ∀ j, FaceAs (G j).1 w.1 (e j) := fun G hG => by
    obtain ⟨y, hy, hn⟩ := back G hG
    refine ⟨y, fun j i a => congrFun (congrFun (hy j) i) a, hn, fun w hw j => ?_⟩
    have h := b5 w j
    rw [hw, Th.apply_symm_apply, hW', hy] at h
    exact h
  refine ⟨V, fV, v, e, b1, b2, b6, b3, fun w j => ⟨_, b5 w j⟩, ?_, fun L c hc => ⟨fun h => ?_, ?_⟩⟩
  · ext c
    constructor
    · rintro ⟨w, hw⟩
      have : c = fun j => cl (W (Th (cl w)) j) := funext fun j => by
        obtain ⟨G, h3, h4⟩ := hw j
        rw [← h3]; exact cl_eq.2 (h4.unique (b5 w j) G.2.1 (W _ j).2.1)
      rw [this]; exact hW _
    · intro hc
      choose G hG using fun j => cl_surj (c j)
      obtain ⟨y, -, -, hy⟩ := take G (by rw [funext hG]; exact hc)
      obtain ⟨w, hw⟩ := cl_surj (Th.symm y)
      exact ⟨w, fun j => ⟨G j, hG j, hy w hw j⟩⟩
  · choose G hG hL using h
    obtain ⟨y, hy, ⟨n, hn⟩, hw⟩ := take G (by rw [funext hG]; exact hc)
    obtain ⟨w, h3, h4⟩ := (b4 (Th.symm y) L).2 (by
      rw [Th.apply_symm_apply]
      rintro (_ | ⟨j, i, a⟩)
      · rw [hn]; exact natCast_mem L n
      · rw [hy]; exact hL j i a)
    exact ⟨w, fun j => ⟨G j, hG j, hw w h3 j⟩, h4⟩
  · rintro ⟨w, hw, hL⟩ j
    obtain ⟨G, h3, h4⟩ := hw j
    obtain ⟨G', h5, h6⟩ := shape_over hg b2 (fun j => ⟨_, b5 (base b2) j⟩) w L ⟨w, rfl, hL⟩ j G.2.1 h4
    exact ⟨⟨G', PT4.GConv.proj_poly G.2.1 h6, by simpa using comb_trans G.2.2 (proj_comb h6)⟩, by rw [← h3]; exact cl_eq.2 (proj_symm h6), h5⟩

end

/-- COROLLARY B: which sets of shapes occur -/
def ShapeSets : Prop :=
  ∀ (d : ℕ), 4 ≤ d → ∀ (J : Type) [Finite J] (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ), (∀ j, r j < d) → ∀ g : ∀ j, I j → Fin (r j) → ℝ, (∀ j, IsPolytope (g j)) → ∀ X : Set (∀ j, Cls (g j)),
    (ShapesOccur d g X ↔ X.Nonempty ∧ SemiAlg (FullL X)) ∧ ((∀ N, ShapesOccurBig d g X N) ↔ X.Nonempty ∧ SemiAlg (FullL X))

theorem shape_sets : ShapeSets := by
  intro d hd J _ I _ r hr g hg X
  have h1 : ShapesOccur d g X → X.Nonempty ∧ SemiAlg (FullL X) := by
    rintro ⟨V, fV, v, e, hv, -, h, rfl⟩
    exact PT4.Fc.Fac.list_only hv fun j => h (base hv) j
  have h2 : X.Nonempty ∧ SemiAlg (FullL X) → ∀ N, ShapesOccurBig d g X N := fun h N => shapes_big hd hr g hg X h.1 h.2 N
  have h3 : (∀ N, ShapesOccurBig d g X N) → ShapesOccur d g X := fun h => by
    obtain ⟨V, fV, v, e, -, a, -, b, c, f, -⟩ := h 0
    exact ⟨V, fV, v, e, a, b, c, f⟩
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h1 (h3 h), h2⟩⟩

end PT4.Cor
