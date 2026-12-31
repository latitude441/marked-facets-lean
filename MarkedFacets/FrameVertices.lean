/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.AffineShapes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Take a chain of faces of the ranks 0, 1, ..., d + 1 through K (`ch_down`, `ch_up` of the library). Choose one new vertex in each face of the chain. In each realization the faces of the chain are faces. In a relation of the chosen
vertices apply the form of the last but one face: the last coefficient is 0, and so on down (`chain_picks`).
The first r + 1 vertices are in K, the first d are in the face G of the rank d of the chain.

=== FIDELITY
Not printed in the paper: "Theorem D holds for all $d\ge4$, and a joint frame map can be defined for all $d\ge4$ and, with fewer columns, for marked faces of any dimensions."
Lean: `frame_vertices` gives the names of the vertices that `joint_frame_map` takes as data, for a marked face K of any dimension r < d of a d-polytope: r + 1 vertices of K and n = d - 1 - r further vertices of a face G that
contains K and is not the whole polytope. The vectors (1, w(v)) of these d vertices are independent in EVERY realization, so the same names
serve for a whole family with one face lattice. In the statement G is a proper face; since it has d independent vertices it is a facet. No cited theorem.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `frame_vertices` WEAKER: one list of names serves for all realizations, but
r = dim K is not stated (r = 0 is allowed), and it is not stated that G does not contain all marked faces. Both are in `joint_frame_map_exists` of FrameData.lean.

Reader, against the printed text: `frame_vertices` DIFFERENT: the paper has no such passage.
-/

open Module

namespace MarkedFacets.Remarks

open MarkedFacets.Challenge MarkedFacets.Solution

/-- **The vertices for the joint frame map.** Let `K` be a non-empty proper face of a `d`-polytope, of dimension `r`. There are `r + 1` vertices of `K`, a facet `G ⊇ K`, and `n = d - 1 - r` further vertices of `G`, such that these `d` vertices are independent in every realization. So one list of names serves for a whole family with one face lattice. -/
theorem frame_vertices {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {K : Set V} (hK : IsFace v K) (ne : K.Nonempty) (pr : K ≠ Set.univ) :
    ∃ (r n : ℕ) (c : Fin (r + 1) → V) (e : Fin n → V) (G : Set V), r + n + 1 = d ∧ (∀ i, c i ∈ K) ∧ K ⊆ G ∧ G ≠ Set.univ ∧ (∀ i, e i ∈ G) ∧
      ∀ w : Realization v, IsFace w.1 K ∧ IsFace w.1 G ∧
        LinearIndependent ℝ (Sum.elim (fun i => ((1 : ℝ), w.1 (c i))) fun i => ((1 : ℝ), w.1 (e i)) : Fin (r + 1) ⊕ Fin n → ℝ × (Fin d → ℝ)) := by
  have vK := (PT4.GConv.isFace_vf v K).1 hK
  have top := PT4.GConv.rk_univ hv
  have k1 := PT4.GConv.face_rk_lt (PT4.GConv.vf_empty v) (Set.empty_ssubset.2 ne)
  have k2 := PT4.GConv.face_rk_lt vK (Set.ssubset_univ_iff.2 pr)
  rw [PT4.GConv.rk_empty] at k1
  rw [top] at k2
  obtain ⟨Z0, c0, e0⟩ := PT4.Dm.Prm.ch_down (PT4.GConv.vf_empty v) _ K vK rfl
  obtain ⟨r, hr⟩ : ∃ r, PT4.GConv.rk (PT4Fin.hom v) K = r + 1 := ⟨PT4.GConv.rk (PT4Fin.hom v) K - 1, by omega⟩
  rw [hr] at c0 e0 k2
  obtain ⟨n, hn⟩ : ∃ n, r + n + 1 = d := ⟨d - 1 - r, by omega⟩
  obtain ⟨Z, c, eq⟩ := PT4.Dm.Prm.ch_up top (n + 1) (r + 1) Z0 (by omega) c0
  have ZK : Z (r + 1) = K := by rw [eq _ le_rfl, e0]
  obtain ⟨b, b1, hb⟩ := chain_picks c
  have fr : ∀ {A : Set V}, IsFace v A → ∀ w : Realization v, IsFace w.1 A := fun h w => by
    have := (w.2.2 _).1 h; rwa [Equiv.coe_refl, Set.image_id] at this
  refine ⟨r, n, fun i => b ⟨i, by omega⟩, fun i => b ⟨r + 1 + i, by omega⟩, Z d, hn, fun i => ?_, ?_, fun q => ?_, fun i => ?_, fun w => ⟨fr hK w, fr ((PT4.GConv.isFace_vf v _).2 (c.1 d (by omega)).1) w, ?_⟩⟩
  · rw [← ZK]; exact c.2 (i + 1) (r + 1) (by omega) (by omega) (b1 ⟨i, by omega⟩)
  · rw [← ZK]; exact c.2 _ _ (by omega) (by omega)
  · have := (c.1 d (by omega)).2; rw [q, top] at this; omega
  · exact c.2 (r + 1 + i + 1) d (by omega) (by omega) (b1 ⟨r + 1 + i, by omega⟩)
  · have li : LinearIndependent ℝ fun i : Fin (d + 1) => ((1 : ℝ), w.1 (b i)) := by
      refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
      have h1 := congrArg Prod.fst hg; have h2 := congrArg Prod.snd hg
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero] at h1 h2
      exact (affineIndependent_iff.1 (hb w)) Finset.univ g h1 h2 i (Finset.mem_univ _)
    let f : Fin (r + 1) ⊕ Fin n → Fin (d + 1) := Sum.elim (fun i => ⟨i, by omega⟩) fun i => ⟨r + 1 + i, by omega⟩
    have fi : Function.Injective f := by
      rintro (i | i) (j | j) q <;> have q := congrArg Fin.val q <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at q
      · exact congrArg _ (Fin.ext q)
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    convert li.comp f fi using 1
    funext x; rcases x with x | x <;> rfl

end MarkedFacets.Remarks
