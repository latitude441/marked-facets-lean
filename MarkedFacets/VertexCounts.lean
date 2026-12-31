/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Challenge
public import MarkedFacets.VertexCountSteps.Faces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Source. Theorem K of the paper. It answers the third sentence of Question 13.5 of version 1. The printed proof is at the end of Section 5, with Proposition A.3 of Section A.9.

=== HAND PROOF
Let j < d and d ≥ 4, let G be a j-polytope, S a non-empty basic set and F_y, y ∈ S, realizations of G with coordinates that are regular on S.
(1) Hosts. For a fixed system of equations the number of the vertices of a host is 6 (N₁ + M₁) + C with free sizes N₁ and M₁. One sum equation, written once more, does not change the solutions and adds 19 vertices, and 19 = 1 modulo 6. So 0 to 5 repetitions give every large number (`MarkedFacets/VertexCountSteps/Input.lean`, `Boxes.lean`, `Hosts.lean`).
(2) The case j = d - 1. The construction of Theorem A(i) puts one host at each vertex of a truncated cone over G. The cone and the hosts' stars are chosen before the hosts. The number of the vertices of P is |vert G| plus the sum of the numbers of the vertices of the hosts. Fix all hosts but one and let the number of this one vary (`MarkedFacets/VertexCountSteps/Gluing.lean`). P is the polytope over a point y₀ of S; a realization w of P is in the class of exactly one point y, and its marked facet is F_y.
(3) The case j < d - 1. The pyramids over the F_y are a regular family of realizations of the pyramid over G. A marked face that is the pyramid over F_y contains the marked face F_y. The polytope P does not change, only the marked list becomes shorter. So the case j + 1 gives the case j with the same number n₀. (2) and (3) are in `MarkedFacets/VertexCountSteps/Faces.lean`.

=== FIDELITY
Statement. For all j < d with d ≥ 4, each j-polytope G, each non-empty basic set S and each family F as above there is a number n₀ such that for EVERY n ≥ n₀ there are a d-polytope P with EXACTLY n vertices, a list e of vertices of P and a homeomorphism Θ from the shape space of P onto S with all properties of Theorem A(i).
1. "All properties of Theorem A(i)" is the predicate `PrescribesFace` of `MarkedFacets/Challenge.lean`, the same that `Theorem_A` uses: Θ is regular in both directions; a class is over a subfield L of ℝ if and only if all coordinates of its point are in L; in every realization w of P the list e is a face with the shape F y, y = Θ [w], vertex by vertex.
2. n₀ is chosen after d, j, G, S and F, and before n. So it depends on these data only. The theorem gives no explicit n₀.
3. The number N of Theorem A(i) is not needed: for given N take n > N.
4. A polytope is given by its list of vertices, each vertex once (`IsPolytope`), so `Fintype.card V` is the number of its vertices.
`proposition_A_3_i`, `proposition_A_3_ii_near` and `proposition_A_3_ii_image` are Proposition A.3; the hand proofs are in `VertexCountSteps/Hosts.lean` and `Gluing.lean`. `proposition_A_3_ii_near` is WEAKER than the first claim of (ii): the form h is the same for the two stars. The claim as printed, with h free, is `proposition_A_3_ii_near_full` in `MarkedFacets/VertexCountsNearStars.lean`. The lock (H3) in `FServedCard` has one more clause than the print: if the given vectors have coordinates in a subfield L of ℝ, then so has the point y. This makes (i) stronger, and (ii) is proved here for hosts with this clause. The whole proposition with (H3) as printed is in `MarkedFacets/VertexCountsPrintedLock.lean`.
Not stated: the growth of the least number of vertices, polynomial time, and several marked faces (Question 13.5). The number of the vertices of P as a sum over the hosts, and formula (A.11) for one host, are steps inside the proofs and have no statement of their own.
No cited theorem and no hypothesis beyond the statement. Axioms: propext, Classical.choice, Quot.sound.
Reader. A separate AI reader read this statement and its definitions without the proofs and compared them with Theorem A(i) and with the third sentence of Question 13.5, before the paper printed Theorem K: the same statement. A second AI reader, who knew that result, compared it with the printed Theorem K: the same statement.
-/

namespace MarkedFacets.VertexCounts

open MarkedFacets.Challenge (IsPolytope Realization ShapeSpace IsBasic IsRegularOn PrescribesFace)

/-- **Every large number of vertices occurs.** Let `j < d` and `d ≥ 4`, let `G` be a `j`-polytope, `S` a non-empty basic set, and `F y`, `y ∈ S`, realizations of `G` whose coordinates are regular on `S`. There is a number `n₀`, which
depends on these data only, such that for every `n ≥ n₀` there are a `d`-polytope `P` with exactly `n` vertices, a list `e` of vertices of `P` and a homeomorphism `Θ` from the shape space of `P` onto `S` with all properties of
Theorem A (i): `Θ` is regular in both directions, a class is over a subfield `L` of `ℝ` if and only if its point has all coordinates in `L`, and in every realization `w` of `P` the list `e` is a face with the shape `F y`, `y = Θ [w]`. -/
theorem every_large_number {j d : ℕ} (hj : j < d) (hd : 4 ≤ d) {I : Type} [Finite I] {G : I → Fin j → ℝ} (hG : IsPolytope G) {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (F : S → Realization G) (hS : IsBasic S) (hne : S.Nonempty)
    (hF : ∀ i a, IsRegularOn S fun y => (F y).1 i a) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ (V : Type) (_ : Fintype V) (P : V → Fin d → ℝ) (e : I → V) (Θ : ShapeSpace P ≃ₜ S), Fintype.card V = n ∧ IsPolytope P ∧ PrescribesFace F P e Θ :=
  PT4.Hd.face_occursLarge hj hd I G hG ν S F hS hne hF

/-- **Proposition A.3 (i).** `FamHostLarge m`: near each list `p0` as in Theorem 4.2 there is a non-empty open set of lists whose stars have hosts with every large number of vertices. Here `m = d + 1` and `r = d - 4`. -/
theorem proposition_A_3_i (r : ℕ) : PT4.Fdm.FamHostLarge (r + 5) :=
  PT4.Fdm.W.Big.famHostLarge r

/-- **Proposition A.3 (ii), the first claim for stars with the same form `h`.** If a star has hosts with every large number of vertices, then so has each star with the same `h` and near forms `p'`. -/
theorem proposition_A_3_ii_near {m : ℕ} {I : Type} [Fintype I] {h : PT4.Dm.EV m} {p : I → PT4.Dm.EV m} (G : PT4.Fdm.FGoodStarLarge h p) :
    ∀ᶠ p' in nhds p, PT4.Dm.Star h p' → PT4.Fdm.FGoodStarLarge h p' :=
  PT4.Fdm.largeGood_open G

open Matrix in
/-- **Proposition A.3 (ii), the second claim.** The image of the star under a rational linear bijection, also after its forms are multiplied by positive rational numbers `b e`. The matrix `M` takes the new forms to the old ones. -/
theorem proposition_A_3_ii_image {m : ℕ} {I : Type} [Fintype I] {h h' : PT4.Dm.EV m} {p p' : I → PT4.Dm.EV m} (G : PT4.Fdm.FGoodStarLarge h p) (S' : PT4.Dm.Star h' p') {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0)
    (Ma : ∀ i j, M i j ∈ PT4.Fa.RQ) {b : I → ℝ} (b0 : ∀ e, 0 < b e) (ba : ∀ e, b e ∈ PT4.Fa.RQ) (hh : h' ᵥ* M = h) (hp : ∀ e, b e • (p' e ᵥ* M) = p e) : PT4.Fdm.FGoodStarLarge h' p' :=
  PT4.Fdm.largeGood_tr G S' hM Ma b0 ba hh hp

end MarkedFacets.VertexCounts
