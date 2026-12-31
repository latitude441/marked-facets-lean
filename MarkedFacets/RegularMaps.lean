/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MarkedFacets.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 2.2: regular functions

PRINTED (2.2): "Sums, products and compositions of regular functions are regular, and so is 1/f if f has no zero. The graph of a regular map S → ℝ^k is a basic set. A bijection between basic sets is biregular if it and its inverse are regular. If Θ : M(P) → S is regular in both directions and S → S' is biregular, the composition is regular in both directions."

HAND PROOF. Write f = p/q and g = p'/q' with polynomials over ℚ and q, q' without a zero on the set. Then f + g = (pq' + p'q)/(qq'), fg = pp'/(qq'), and 1/f = q/p if f has no zero. By induction on the polynomial, a polynomial in regular functions is regular. A regular function u = p/q of the coordinates of F(x) is therefore a quotient of two regular functions of x, and the denominator has no zero. The graph of f = (p_k/q_k)_k over the basic set S is given by the equations and strict inequalities of S in the first coordinates and by the equations q_k(y) z_k = p_k(y); at the points of S no q_k is 0. For the last sentence, the coordinates of φ Θ are compositions of regular functions, and the inverse is a regular choice of realizations composed with φ⁻¹.

LEAN. The definitions of a regular function are those of the statement file: `IsRegular co f` for coordinates `co` on any space, `IsRegularOn` for a set of points, `IsRegularMap` for maps between sets. `regular_add`, `regular_mul`, `regular_inv`, `regular_comp`, `regular_map_comp` are the first sentence; `graph_basic` is the second, for finitely many coordinates; `biregular_comp` is the last. In `graph_basic` the points of the graph have the coordinates of y and then those of f(y).

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `regular_add`, `regular_mul`, `regular_inv`, `regular_comp`, `regular_map_comp`, `graph_basic`, `biregular_comp` SAME. `biregular_comp` asks for a homeomorphism; a biregular bijection is one.
-/

open MvPolynomial MarkedFacets.Challenge

namespace MarkedFacets.Remarks

section
variable {X ν : Type} {co : X → ν → ℝ} {f g : X → ℝ}

theorem regular_poly (p : MvPolynomial ν ℚ) : IsRegular co fun x => aeval (co x) p := ⟨p, 1, fun x => by simp⟩

/-- **2.2.** Sums of regular functions are regular. -/
theorem regular_add (hf : IsRegular co f) (hg : IsRegular co g) : IsRegular co fun x => f x + g x := by
  obtain ⟨p, q, h⟩ := hf; obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * q' + q * p', q * q', fun x => ⟨?_, ?_⟩⟩
  · rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1
  · beta_reduce; rw [(h x).2, (h' x).2, div_add_div _ _ (h x).1 (h' x).1]; simp

/-- **2.2.** Products of regular functions are regular. -/
theorem regular_mul (hf : IsRegular co f) (hg : IsRegular co g) : IsRegular co fun x => f x * g x := by
  obtain ⟨p, q, h⟩ := hf; obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * p', q * q', fun x => ⟨?_, ?_⟩⟩
  · rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1
  · beta_reduce; rw [(h x).2, (h' x).2, div_mul_div_comm]; simp

/-- **2.2.** `1/f` is regular if `f` is regular and has no zero. -/
theorem regular_inv (hf : IsRegular co f) (h0 : ∀ x, f x ≠ 0) : IsRegular co fun x => 1 / f x := by
  obtain ⟨p, q, h⟩ := hf
  refine ⟨q, p, fun x => ⟨fun z => h0 x ?_, ?_⟩⟩
  · rw [(h x).2, z, zero_div]
  · beta_reduce; rw [(h x).2, one_div_div]

/-- A polynomial in regular functions is regular. -/
theorem regular_subst {μ : Type} {G : X → μ → ℝ} (hG : ∀ k, IsRegular co fun x => G x k) (p : MvPolynomial μ ℚ) : IsRegular co fun x => aeval (G x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using regular_poly (co := co) (C a)
  | add p q hp hq => simpa using regular_add hp hq
  | mul_X p i hp => simpa using regular_mul hp (hG i)

/-- Compositions of regular functions are regular, for coordinates on any two spaces. -/
theorem regular_comp {Y μ : Type} {co' : Y → μ → ℝ} {F : X → Y} (hF : ∀ k, IsRegular co fun x => co' (F x) k) {u : Y → ℝ} (hu : IsRegular co' u) :
    IsRegular co fun x => u (F x) := by
  obtain ⟨p, q, h⟩ := hu
  have a := regular_mul (regular_subst hF p) (regular_inv (regular_subst hF q) fun x => (h (F x)).1)
  have : (fun x => u (F x)) = fun x => aeval (co' (F x)) p * (1 / aeval (co' (F x)) q) := funext fun x => by rw [(h (F x)).2, mul_one_div]
  rw [this]; exact a

end

section
variable {ν μ κ : Type} {S : Set (ν → ℝ)} {T : Set (μ → ℝ)} {U : Set (κ → ℝ)}

/-- **2.2.** A composition of regular maps is regular. -/
theorem regular_map_comp {f : S → T} {g : T → U} (hf : IsRegularMap f) (hg : IsRegularMap g) : IsRegularMap (g ∘ f) := fun k => regular_comp (F := f) hf (hg k)

/-- **2.2.** "The graph of a regular map `S → ℝ^k` is a basic set." -/
theorem graph_basic [Finite κ] (hS : IsBasic S) {f : S → κ → ℝ} (hf : ∀ k, IsRegularOn S fun y => f y k) : IsBasic {z : ν ⊕ κ → ℝ | ∃ y : S, z = Sum.elim y.1 (f y)} := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨E, P, rfl⟩ := hS
  choose p q h using hf
  refine ⟨E.image (rename Sum.inl) ∪ Finset.univ.image fun k => rename Sum.inl (q k) * X (Sum.inr k) - rename Sum.inl (p k), P.image (rename Sum.inl), ?_⟩
  ext z
  have ren : ∀ u : MvPolynomial ν ℚ, aeval z (rename (Sum.inl : ν → ν ⊕ κ) u) = aeval (fun i => z (.inl i)) u := fun u => by rw [aeval_rename]; rfl
  simp only [Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ (⟨u, hu, rfl⟩ | ⟨k, rfl⟩)
      · rw [ren]; exact y.2.1 u hu
      · rw [map_sub, map_mul, ren, ren, aeval_X]
        have := h k y
        simp only [Sum.elim_inl, Sum.elim_inr]
        have q := this.2; beta_reduce at q
        rw [q, mul_div_cancel₀ _ this.1, sub_self]
    · rintro _ ⟨u, hu, rfl⟩; rw [ren]; exact y.2.2 u hu
  · rintro ⟨h1, h2⟩
    let y : {x : ν → ℝ | (∀ f ∈ E, aeval x f = 0) ∧ ∀ f ∈ P, 0 < aeval x f} :=
      ⟨fun i => z (.inl i), fun u hu => by rw [← ren]; exact h1 _ (.inl ⟨u, hu, rfl⟩), fun u hu => by rw [← ren]; exact h2 _ ⟨u, hu, rfl⟩⟩
    refine ⟨y, funext fun a => ?_⟩
    rcases a with i | k
    · rfl
    · have e := h1 _ (.inr ⟨k, rfl⟩)
      rw [map_sub, map_mul, ren, ren, aeval_X, sub_eq_zero] at e
      have := h k y
      show z (.inr k) = f y k
      have q := this.2; beta_reduce at q
      rw [q, eq_div_iff this.1, mul_comm]; exact e

/-- **2.2.** "If `Θ : M(P) → S` is regular in both directions and `S → S'` is biregular, the composition is regular in both directions." -/
theorem biregular_comp {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {Θ : ShapeSpace v ≃ₜ S} (hΘ : IsBiregular Θ) (φ : S ≃ₜ T) (h : IsRegularMap φ) (h' : IsRegularMap φ.symm) :
    IsBiregular (Θ.trans φ) := by
  obtain ⟨a, W, b, c⟩ := hΘ
  exact ⟨fun n => regular_comp (F := fun w : Realization v => Θ (classOf w)) a (h n), fun y => W (φ.symm y), fun y => b _, fun x k => regular_comp (F := φ.symm) h' (c x k)⟩

end

end MarkedFacets.Remarks
