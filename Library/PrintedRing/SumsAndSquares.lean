/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.BasicSquare

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The system of sums and squares over ℚ-algebras

=== SOURCE
Section A.2, the step on a normal form of a basic set, and Section A.10, proof of (R1): "All other names of Σ are introduced one after the other, and over every ℚ-algebra the equations determine each of them as a polynomial with rational coefficients in the earlier ones."

=== HAND PROOF
A program (`Prog`) is a list of names whose values are polynomials over ℚ in some free names, with sum equations x_i + x_j = x_l + g and square equations 2(x_j + 3) = (x_i + 2)² that force these values over every ℚ-algebra. Names are added one after the other.
(1) A sum or a difference of two names (`Ad.add`, `Ad.sub`), a square equation (`Ad.sqr`): the new name is linear in its equation, with the coefficient 1 or 2.
(2) Division of a name p by an integer N ≥ 2 (`Ad.div`): names for r, 2r, …, (N-1)r with the sums r + kr = (k+1)r, and r + (N-1)r = p. So N r = p, and r = p/N in a ℚ-algebra. The constant 1/3 comes from a + a = b, b + b = a + 1 (`start`).
(3) Products (`Ad.prod`): with Q(x) = (x + 2)²/2 - 3, c = 2/3, h = 1/3000 the difference Q(c + h(u + v)) - Q(c + hu) - Q(c + hv) + Q(c) is h²uv.
(4) Each polynomial P is, up to a positive rational factor, a difference p - q of two names (`names`), so P = 0 is the sum equation q + 1/3 = p + 1/3 with a common name for p + 1/3 (`outputs`).
On the open cube of the free names all values are in (0, 1), and x_i is within 1/1000 of 2/3 in the square equations. An identity of polynomials over ℚ that holds on the cube holds in ℚ[x] (`cube_id`), and so over each ℚ-algebra.

=== STATEMENTS
**`systemR`** : for a list of polynomials c over ℚ there are lists L, Q of sum and square equations and polynomials X_j such that over each ℚ-algebra the solutions of L and Q are the lists (X_j(z))_j with c(z) = 0 for all c; on the cube the values are in (0, 1).
FIDELITY. This is the normal form of Section A.2 with the uniqueness over every ℚ-algebra; the construction is the one of the paper and of `MarkedFacets/ShortProofs/BasicNormalForm.lean`, where the uniqueness is stated over ℝ. The scaling of the affine equations is done summand by summand.
-/

open MvPolynomial PT4.Ari
open PL.M1

namespace PT4.SumSq

@[simp] theorem ev_nat {ι : Type*} (z : ι → ℝ) (n : ℕ) : ev z (n : MvPolynomial ι ℚ) = n := by simp [ev]
@[simp] theorem ev_ofNat {ι : Type*} (z : ι → ℝ) (n : ℕ) [n.AtLeastTwo] : ev z (OfNat.ofNat n : MvPolynomial ι ℚ) = OfNat.ofNat n := by simp [ev]

variable {ι : Type} {ν κ : Type}

/-- the open unit cube of the free names -/
def Cu (ι : Type) : Set (ι → ℝ) := {z | ∀ i, 0 < z i ∧ z i < 1}

/-- the equations `x_i + x_j = x_l + g` -/
def Lin {A : Type} [CommRing A] (x : ν → A) (L : List (ν × ν × ν × ℕ)) : Prop := ∀ r ∈ L, x r.1 + x r.2.1 = x r.2.2.1 + (r.2.2.2 : A)

/-- the equations `2 (x_j + 3) = (x_i + 2)^2` -/
def Sqr {A : Type} [CommRing A] (x : ν → A) (Q : List (ν × ν)) : Prop := ∀ r ∈ Q, 2 * (x r.2 + 3) = (x r.1 + 2) ^ 2

/-- an identity on the open cube is an identity of polynomials -/
theorem cube_id {P P' : MvPolynomial ι ℚ} (h : ∀ z ∈ Cu ι, ev z P = ev z P') : P = P' := by
  refine MvPolynomial.funext_set (fun _ => Set.Ioo (0 : ℚ) 1) (fun _ => Set.Ioo_infinite one_pos) fun x hx => ?_
  have c : ∀ p : MvPolynomial ι ℚ, ev (fun i => (x i : ℝ)) p = ((eval x p : ℚ) : ℝ) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [ev_add, hp, hq, map_add]; push_cast; rfl
    | mul_X p i hp => rw [ev_mul, hp, ev_X, map_mul, eval_X]; push_cast; rfl
  have := h (fun i => (x i : ℝ)) fun i => by
    obtain ⟨a, b⟩ := hx i (Set.mem_univ i)
    show (0 : ℝ) < (x i : ℝ) ∧ (x i : ℝ) < 1
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  rw [c, c] at this; exact_mod_cast this

theorem aev_id {A : Type} [CommRing A] [Algebra ℚ A] (w : ι → A) {P P' : MvPolynomial ι ℚ} (h : P = P') : aeval w P = aeval w P' := by rw [h]

theorem nat_cancel {A : Type} [CommRing A] [Algebra ℚ A] {n : ℕ} (hn : n ≠ 0) {a b : A} (h : (n : A) * a = n * b) : a = b := by
  have u : IsUnit (n : A) := by
    have := (IsUnit.mk0 (n : ℚ) (by exact_mod_cast hn)).map (algebraMap ℚ A)
    rwa [map_natCast] at this
  exact u.mul_left_cancel h

/-- names with their values as polynomials in the free names; the equations force these values over every ℚ-algebra -/
structure Prog (X : ν → MvPolynomial ι ℚ) (e : ι → ν) (L : List (ν × ν × ν × ℕ)) (Q : List (ν × ν)) : Prop where
  g01 : ∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1
  pos : ∀ z ∈ Cu ι, ∀ j, 0 < ev z (X j) ∧ ev z (X j) < 1
  lin : ∀ z ∈ Cu ι, Lin (fun j => ev z (X j)) L
  sq : ∀ z ∈ Cu ι, Sqr (fun j => ev z (X j)) Q
  near : ∀ z ∈ Cu ι, ∀ r ∈ Q, |ev z (X r.1) - 2 / 3| < 1 / 1000
  coord : ∀ i, X (e i) = MvPolynomial.X i
  uniq : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : ν → A), Lin x L → Sqr x Q → ∀ j, x j = aeval (fun i => x (e i)) (X j)

/-- the equations hold for the values of the polynomials over every ℚ-algebra -/
theorem Prog.eqs {X : ν → MvPolynomial ι ℚ} {e : ι → ν} {L Q} (P : Prog X e L Q) {A : Type} [CommRing A] [Algebra ℚ A] (z : ι → A) : Lin (fun j => aeval z (X j)) L ∧ Sqr (fun j => aeval z (X j)) Q := by
  constructor
  · intro r hr
    have := aev_id z (cube_id (P := X r.1 + X r.2.1) (P' := X r.2.2.1 + C (r.2.2.2 : ℚ)) fun z hz => by rw [ev_add, ev_add, ev_C]; push_cast; exact P.lin z hz r hr)
    rwa [map_add, map_add, aeval_C, map_natCast] at this
  · intro r hr
    have := aev_id z (cube_id (P := C 2 * (X r.2 + C 3)) (P' := (X r.1 + C 2) ^ 2) fun z hz => by simp only [ev_mul, ev_add, ev_C, ev_pow]; push_cast; exact P.sq z hz r hr)
    simpa only [map_mul, map_add, map_pow, aeval_C, map_ofNat] using this

/-- add names whose values are forced by new equations -/
theorem Prog.ext {X : ν → MvPolynomial ι ℚ} {e : ι → ν} {L Q} (P : Prog X e L Q) (R : κ → MvPolynomial ι ℚ) (L2 : List ((ν ⊕ κ) × (ν ⊕ κ) × (ν ⊕ κ) × ℕ)) (Q2 : List ((ν ⊕ κ) × (ν ⊕ κ)))
    (h0 : ∀ r ∈ L2, r.2.2.2 = 0 ∨ r.2.2.2 = 1) (h1 : ∀ z ∈ Cu ι, ∀ k, 0 < ev z (R k) ∧ ev z (R k) < 1) (h2 : ∀ z ∈ Cu ι, Lin (fun j => ev z (Sum.elim X R j)) L2)
    (h3 : ∀ z ∈ Cu ι, Sqr (fun j => ev z (Sum.elim X R j)) Q2) (h4 : ∀ z ∈ Cu ι, ∀ r ∈ Q2, |ev z (Sum.elim X R r.1) - 2 / 3| < 1 / 1000)
    (h5 : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (w : ι → A) (x : ν ⊕ κ → A), (∀ j, x (.inl j) = aeval w (X j)) → Lin x L2 → Sqr x Q2 → ∀ k, x (.inr k) = aeval w (R k)) :
    Prog (Sum.elim X R) (fun i => .inl (e i)) (L.map (fun r => (.inl r.1, .inl r.2.1, .inl r.2.2.1, r.2.2.2)) ++ L2) (Q.map (fun r => (.inl r.1, .inl r.2)) ++ Q2) := by
  have la : ∀ {A : Type} [CommRing A] (x : ν ⊕ κ → A), Lin x (L.map (fun r => (.inl r.1, .inl r.2.1, .inl r.2.2.1, r.2.2.2)) ++ L2) ↔ Lin (fun j => x (.inl j)) L ∧ Lin x L2 := fun x => by
    simp only [Lin, List.mem_append, List.mem_map]
    exact ⟨fun h => ⟨fun r hr => h _ (.inl ⟨r, hr, rfl⟩), fun r hr => h r (.inr hr)⟩, by rintro ⟨h, h'⟩ _ (⟨r, hr, rfl⟩ | hr); exacts [h r hr, h' _ hr]⟩
  have qa : ∀ {A : Type} [CommRing A] (x : ν ⊕ κ → A), Sqr x (Q.map (fun r => (.inl r.1, .inl r.2)) ++ Q2) ↔ Sqr (fun j => x (.inl j)) Q ∧ Sqr x Q2 := fun x => by
    simp only [Sqr, List.mem_append, List.mem_map]
    exact ⟨fun h => ⟨fun r hr => h _ (.inl ⟨r, hr, rfl⟩), fun r hr => h r (.inr hr)⟩, by rintro ⟨h, h'⟩ _ (⟨r, hr, rfl⟩ | hr); exacts [h r hr, h' _ hr]⟩
  refine ⟨fun r hr => ?_, fun z hz j => ?_, fun z hz => (la _).2 ⟨P.lin z hz, h2 z hz⟩, fun z hz => (qa _).2 ⟨P.sq z hz, h3 z hz⟩, fun z hz r hr => ?_, P.coord, fun A _ _ x hl hq j => ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr; exact P.g01 r hr'
    · exact h0 r hr
  · rcases j with j | k; exacts [P.pos z hz j, h1 z hz k]
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr; exact P.near z hz r hr'
    · exact h4 z hz r hr
  · have u := P.uniq A (fun j => x (.inl j)) ((la x).1 hl).1 ((qa x).1 hq).1
    rcases j with j | k
    · exact u j
    · exact h5 A _ x u ((la x).1 hl).2 ((qa x).1 hq).2 k

/-- the polynomials of the set F are values of names -/
def Good (F : Set (MvPolynomial ι ℚ)) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (X : ν → MvPolynomial ι ℚ) (e : ι → ν) (L : List (ν × ν × ν × ℕ)) (Q : List (ν × ν)), Prog X e L Q ∧ ∀ p ∈ F, ∃ j, X j = p

theorem Good.mono {F F' : Set (MvPolynomial ι ℚ)} (h : Good F) (s : F' ⊆ F) : Good F' := by
  obtain ⟨ν, i, X, e, L, Q, P, c⟩ := h; exact ⟨ν, i, X, e, L, Q, P, fun p hp => c p (s hp)⟩

/-- p can be adjoined whenever the polynomials of F0 are there -/
def Ad (F0 : Set (MvPolynomial ι ℚ)) (p : MvPolynomial ι ℚ) : Prop := ∀ F, F0 ⊆ F → Good F → Good (insert p F)

theorem Ad.trans {F0 : Set (MvPolynomial ι ℚ)} {p q} (h1 : Ad F0 p) (h2 : Ad (insert p F0) q) : Ad F0 q := fun F hF G =>
  (h2 (insert p F) (Set.insert_subset_insert hF) (h1 F hF G)).mono (Set.insert_subset_insert (Set.subset_insert _ _))

theorem Ad.of_mem {F0 : Set (MvPolynomial ι ℚ)} {p} (h : p ∈ F0) : Ad F0 p := fun F hF G => G.mono (Set.insert_subset (hF h) le_rfl)

theorem Ad.up {F0 F1 : Set (MvPolynomial ι ℚ)} {p} (h : Ad F0 p) (s : F0 ⊆ F1) : Ad F1 p := fun F hF G => h F (s.trans hF) G

/-- one new name, from two names p, q: r = p + q - g -/
theorem Ad.add {F0 : Set (MvPolynomial ι ℚ)} {p q r} (hp : p ∈ F0) (hq : q ∈ F0) {g : ℕ} (hg : g = 0 ∨ g = 1) (h : ∀ z ∈ Cu ι, (0 < ev z r ∧ ev z r < 1) ∧ ev z p + ev z q = ev z r + g) : Ad F0 r := by
  rintro F hF ⟨ν, i, X, e, L, Q, P, c⟩
  obtain ⟨jp, rfl⟩ := c p (hF hp); obtain ⟨jq, rfl⟩ := c q (hF hq)
  refine ⟨ν ⊕ Unit, inferInstance, _, _, _, _, P.ext (fun _ => r) [(.inl jp, .inl jq, .inr (), g)] [] (by simpa using hg) (fun z hz _ => (h z hz).1) (fun z hz => by simpa [Lin] using (h z hz).2) (fun z hz => by simp [Sqr]) (fun z hz => by simp) (fun A _ _ w x hx hl _ k => ?_), ?_⟩
  · have k1 := hl _ (List.mem_singleton_self _); simp only [hx] at k1
    have k2 := aev_id w (cube_id (P := X jp + X jq) (P' := r + C (g : ℚ)) fun z hz => by rw [ev_add, ev_add, ev_C, (h z hz).2]; push_cast; rfl)
    rw [map_add, map_add, aeval_C, map_natCast] at k2
    show x (.inr ()) = _
    linear_combination k2 - k1
  · rintro s (rfl | hs)
    · exact ⟨.inr (), rfl⟩
    · obtain ⟨j, hj⟩ := c s hs; exact ⟨.inl j, hj⟩

/-- one new name, transposed: r + q = p + g -/
theorem Ad.sub {F0 : Set (MvPolynomial ι ℚ)} {p q r} (hp : p ∈ F0) (hq : q ∈ F0) (h : ∀ z ∈ Cu ι, (0 < ev z r ∧ ev z r < 1) ∧ ev z r + ev z q = ev z p) : Ad F0 r := by
  rintro F hF ⟨ν, i, X, e, L, Q, P, c⟩
  obtain ⟨jp, rfl⟩ := c p (hF hp); obtain ⟨jq, rfl⟩ := c q (hF hq)
  refine ⟨ν ⊕ Unit, inferInstance, _, _, _, _, P.ext (fun _ => r) [(.inr (), .inl jq, .inl jp, 0)] [] (by simp) (fun z hz _ => (h z hz).1) (fun z hz => by simpa [Lin] using (h z hz).2) (fun z hz => by simp [Sqr]) (fun z hz => by simp) (fun A _ _ w x hx hl _ k => ?_), ?_⟩
  · have k1 := hl _ (List.mem_singleton_self _); simp only [hx, Nat.cast_zero] at k1
    have k2 := aev_id w (cube_id (P := r + X jq) (P' := X jp) fun z hz => by rw [ev_add, (h z hz).2])
    rw [map_add] at k2
    show x (.inr ()) = _
    linear_combination k1 - k2
  · rintro s (rfl | hs)
    · exact ⟨.inr (), rfl⟩
    · obtain ⟨j, hj⟩ := c s hs; exact ⟨.inl j, hj⟩

/-- one new name by a square equation -/
theorem Ad.sqr {F0 : Set (MvPolynomial ι ℚ)} {p r} (hp : p ∈ F0) (h : ∀ z ∈ Cu ι, (0 < ev z r ∧ ev z r < 1) ∧ ev z r = (ev z p + 2) ^ 2 / 2 - 3 ∧ |ev z p - 2 / 3| < 1 / 1000) : Ad F0 r := by
  rintro F hF ⟨ν, i, X, e, L, Q, P, c⟩
  obtain ⟨jp, rfl⟩ := c p (hF hp)
  refine ⟨ν ⊕ Unit, inferInstance, _, _, _, _, P.ext (fun _ => r) [] [(.inl jp, .inr ())] (by simp) (fun z hz _ => (h z hz).1) (fun z hz => by simp [Lin]) (fun z hz => ?_) (fun z hz => by simpa using (h z hz).2.2) (fun A _ _ w x hx _ hq k => ?_), ?_⟩
  · intro s hs; rw [List.mem_singleton.1 hs]; show 2 * (ev z r + 3) = (ev z (X jp) + 2) ^ 2; rw [(h z hz).2.1]; ring
  · have k1 := hq _ (List.mem_singleton_self _); simp only [hx] at k1
    have k2 := aev_id w (cube_id (P := C 2 * (r + C 3)) (P' := (X jp + C 2) ^ 2) fun z hz => by simp only [ev_mul, ev_add, ev_C, ev_pow]; rw [(h z hz).2.1]; push_cast; ring)
    simp only [map_mul, map_add, map_pow, map_ofNat] at k2
    show x (.inr ()) = _
    exact nat_cancel (A := A) two_ne_zero (by push_cast; linear_combination k1 - k2)
  · rintro s (rfl | hs)
    · exact ⟨.inr (), rfl⟩
    · obtain ⟨j, hj⟩ := c s hs; exact ⟨.inl j, hj⟩

/-- division by an integer N ≥ 2: the quotient is forced by repeated addition back to its dividend -/
theorem Ad.div {F0 : Set (MvPolynomial ι ℚ)} {p r} (hp : p ∈ F0) {N : ℕ} (hN : 2 ≤ N) (h : ∀ z ∈ Cu ι, (N : ℝ) * ev z r = ev z p) : Ad F0 r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rintro F hF ⟨ν, i, X, e, L, Q, P, c⟩
  obtain ⟨jp, rfl⟩ := c p (hF hp)
  have rp : ∀ z ∈ Cu ι, 0 < ev z r := fun z hz => by
    have := (P.pos z hz jp).1; rw [← h z hz] at this; exact pos_of_mul_pos_right this (Nat.cast_nonneg _)
  have vR : ∀ z (k : Fin (n + 1)), ev z (C ((k : ℕ) + 1 : ℚ) * r) = ((k : ℕ) + 1 : ℝ) * ev z r := fun z k => by simp
  refine ⟨ν ⊕ Fin (n + 1), inferInstance, _, _, _, _, P.ext (fun k : Fin (n + 1) => C ((k : ℕ) + 1 : ℚ) * r)
    ((.inr 0, .inr (Fin.last n), .inl jp, 0) :: (List.finRange n).map fun k => (.inr 0, .inr k.castSucc, .inr k.succ, 0)) [] (fun r hr => ?_) (fun z hz k => ?_) (fun z hz s hs => ?_) (fun z hz => by simp [Sqr]) (fun z hz => by simp) (fun A _ _ w x hx hl _ => ?_), ?_⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact .inl rfl
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr; exact .inl rfl
  · rw [vR]
    have k1 : ((k : ℕ) : ℝ) + 1 < ((2 + n : ℕ) : ℝ) := by have := k.2; exact_mod_cast (by omega : (k : ℕ) + 1 < 2 + n)
    have := mul_lt_mul_of_pos_right k1 (rp z hz)
    rw [h z hz] at this
    exact ⟨mul_pos (by positivity) (rp z hz), this.trans (P.pos z hz jp).2⟩
  · rcases List.mem_cons.1 hs with rfl | hs
    · show ev z (C _ * r) + ev z (C _ * r) = ev z (X jp) + ((0 : ℕ) : ℝ)
      rw [vR, vR, ← h z hz]; push_cast; simp; ring
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
      show ev z (C _ * r) + ev z (C _ * r) = ev z (C _ * r) + ((0 : ℕ) : ℝ)
      rw [vR, vR, vR]; push_cast; simp; ring
  · have a0 := hl _ List.mem_cons_self
    have a1 : ∀ k : Fin n, x (.inr 0) + x (.inr k.castSucc) = x (.inr k.succ) + ((0 : ℕ) : A) := fun k => hl _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩))
    have a2 : ∀ k : Fin (n + 1), x (.inr k) = ((k : ℕ) + 1 : A) * x (.inr 0) := fun k => by
      refine Fin.induction (motive := fun k : Fin (n + 1) => x (.inr k) = ((k : ℕ) + 1 : A) * x (.inr 0)) ?_ (fun k ih => ?_) k
      · rw [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
      have := a1 k
      rw [ih] at this
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_zero, add_zero] at this ⊢
      push_cast; linear_combination -this
    have k2 := aev_id w (cube_id (P := C ((2 + n : ℕ) : ℚ) * r) (P' := X jp) fun z hz => by rw [ev_mul, ev_C, ← h z hz]; push_cast; rfl)
    rw [map_mul, aeval_C, map_natCast] at k2
    have a3 : x (.inr 0) = aeval w r := by
      simp only [hx, Nat.cast_zero, add_zero] at a0
      rw [a2 (Fin.last n), ← k2, Fin.val_last] at a0
      exact nat_cancel (A := A) (n := 2 + n) (by omega) (by push_cast at a0 ⊢; linear_combination a0)
    intro k; rw [map_mul, aeval_C, a2, a3]; simp
  · rintro s (rfl | hs)
    · exact ⟨.inr 0, by simp⟩
    · obtain ⟨j, hj⟩ := c s hs; exact ⟨.inl j, hj⟩

/-- an integer multiple by repeated addition -/
theorem Ad.mul {F0 : Set (MvPolynomial ι ℚ)} {p : MvPolynomial ι ℚ} (hp : p ∈ F0) (h0 : ∀ z ∈ Cu ι, 0 < ev z p) : ∀ N : ℕ, 1 ≤ N → (∀ z ∈ Cu ι, (N : ℝ) * ev z p < 1) → Ad F0 (C (N : ℚ) * p) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro _; rw [Nat.cast_one, C_1, one_mul]; exact Ad.of_mem hp
  | succ N hN ih =>
    intro h
    have k : ∀ z ∈ Cu ι, (N : ℝ) * ev z p < 1 := fun z hz => by have := h z hz; push_cast at this; linarith [h0 z hz]
    refine (ih k).trans (Ad.add (p := C (N : ℚ) * p) (q := p) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hp) (g := 0) (.inl rfl) fun z hz => ⟨⟨?_, ?_⟩, ?_⟩)
    · simp only [ev_mul, ev_C]; have := h0 z hz; push_cast; positivity
    · have := h z hz; simpa using this
    · simp; ring

theorem evext {p q : MvPolynomial ι ℚ} (h : ∀ z : ι → ℝ, ev z p = ev z q) : p = q := by
  refine MvPolynomial.funext fun x => ?_
  have c : ∀ p : MvPolynomial ι ℚ, ev (fun i => (x i : ℝ)) p = ((eval x p : ℚ) : ℝ) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [ev_add, hp, hq, map_add]; push_cast; rfl
    | mul_X p i hp => rw [ev_mul, hp, ev_X, map_mul, eval_X]; push_cast; rfl
  have := h fun i => (x i : ℝ)
  rw [c, c] at this; exact_mod_cast this

/-- the start: the free names and a = 1/3, b = 2/3, forced by a + a = b, b + b = a + 1 -/
noncomputable def Bs (ι : Type) : Set (MvPolynomial ι ℚ) := insert (C (1 / 3)) (insert (C (2 / 3)) (Set.range MvPolynomial.X))

theorem start [Fintype ι] : Good (Bs ι) := by
  let σ := Fintype.equivFin ι
  refine ⟨Fin (Fintype.card ι) ⊕ Bool, inferInstance, Sum.elim (fun k => MvPolynomial.X (σ.symm k)) fun b => if b then C (2 / 3) else C (1 / 3), fun i => .inl (σ i),
    [(.inr false, .inr false, .inr true, 0), (.inr true, .inr true, .inr false, 1)], [], ⟨by simp, fun z hz j => ?_, fun z hz => ?_, fun z hz => by simp [Sqr], fun z hz => by simp, fun i => by simp, fun A _ _ x hl _ j => ?_⟩, ?_⟩
  · rcases j with j | (_ | _)
    · simpa using hz _
    · simp; norm_num
    · simp; norm_num
  · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
    · simp; norm_num
    · rw [List.mem_singleton.1 hr]; simp; norm_num
  · have a := hl _ List.mem_cons_self
    have b := hl _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    simp only [Nat.cast_zero, Nat.cast_one, add_zero] at a b
    have a1 : (3 : ℕ) * x (.inr false) = 1 := by push_cast; linear_combination 2 * a + b
    have q1 : ∀ q : ℚ, (3 : ℕ) * algebraMap ℚ A q = algebraMap ℚ A (3 * q) := fun q => by rw [map_mul, map_ofNat]; norm_num
    have a2 : x (.inr false) = algebraMap ℚ A (1 / 3) := nat_cancel (A := A) three_ne_zero (by rw [a1, q1]; norm_num)
    rcases j with j | (_ | _)
    · simp
    · show _ = aeval _ (C (1 / 3) : MvPolynomial ι ℚ)
      rw [aeval_C]; exact a2
    · show _ = aeval _ (C (2 / 3) : MvPolynomial ι ℚ)
      rw [aeval_C, show (2 / 3 : ℚ) = 1 / 3 + 1 / 3 by norm_num, map_add, ← a2]; exact a.symm
  · rintro p (rfl | rfl | ⟨i, rfl⟩)
    exacts [⟨.inr false, rfl⟩, ⟨.inr true, rfl⟩, ⟨.inl (σ i), by simp⟩]

/-- PRODUCTS. With Q(x) = (x + 2)^2/2 - 3, c = 2/3, h = 1/3000: w = uv iff Q(c + h(u + v)) - Q(c + hu) - Q(c + hv) + Q(c) = h^2 w -/
theorem Ad.prod {F0 : Set (MvPolynomial ι ℚ)} {p q : MvPolynomial ι ℚ} (hB : C (2 / 3) ∈ F0) (hp : p ∈ F0) (hq : q ∈ F0) (rp : ∀ z ∈ Cu ι, 0 < ev z p ∧ ev z p < 1) (rq : ∀ z ∈ Cu ι, 0 < ev z q ∧ ev z q < 1) : Ad F0 (p * q) := by
  let hu : MvPolynomial ι ℚ := C (1 / 3000) * p
  let hv : MvPolynomial ι ℚ := C (1 / 3000) * q
  let x1 : MvPolynomial ι ℚ := C (2 / 3) + hu
  let x2 : MvPolynomial ι ℚ := C (2 / 3) + hv
  let x3 : MvPolynomial ι ℚ := x1 + hv
  let sq : MvPolynomial ι ℚ → MvPolynomial ι ℚ := fun x => C (1 / 2) * (x + C 2) ^ 2 + C (-3)
  let d1 : MvPolynomial ι ℚ := sq x3 + -sq x1
  let d2 : MvPolynomial ι ℚ := sq x2 + -sq (C (2 / 3))
  let d3 : MvPolynomial ι ℚ := d1 + -d2
  let w1 : MvPolynomial ι ℚ := C ((3000 : ℕ) : ℚ) * d3
  have e : p * q = C ((3000 : ℕ) : ℚ) * w1 := evext fun z => by simp [w1, d3, d2, d1, sq, x3, x2, x1, hu, hv]; ring
  rw [e]
  have eq3 : ∀ z, ev z d3 = 1 / 9000000 * (ev z p * ev z q) := fun z => by simp [d3, d2, d1, sq, x3, x2, x1, hu, hv]; ring
  refine Ad.trans (Ad.div (r := hu) hp (N := 3000) (by norm_num) fun z _ => by simp [hu]) ?_
  refine Ad.trans (Ad.div (p := q) (r := hv) (by simp [hq]) (N := 3000) (by norm_num) fun z _ => by simp [hv]) ?_
  refine Ad.trans (Ad.add (p := C (2 / 3)) (q := hu) (r := x1) (by simp [hB]) (by simp) (g := 0) (.inl rfl) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; simp [x1, hu]; constructor <;> linarith
  refine Ad.trans (Ad.add (p := C (2 / 3)) (q := hv) (r := x2) (by simp [hB]) (by simp) (g := 0) (.inl rfl) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := rq z hz; simp [x2, hv]; constructor <;> linarith
  refine Ad.trans (Ad.add (p := x1) (q := hv) (r := x3) (by simp) (by simp) (g := 0) (.inl rfl) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; obtain ⟨a', b'⟩ := rq z hz; simp [x3, x1, hu, hv]; constructor <;> linarith
  have sr : ∀ z (x : MvPolynomial ι ℚ), 2 / 3 ≤ ev z x → ev z x < 2 / 3 + 1 / 1000 → (0 < ev z (sq x) ∧ ev z (sq x) < 1) ∧ ev z (sq x) = (ev z x + 2) ^ 2 / 2 - 3 ∧ |ev z x - 2 / 3| < 1 / 1000 := fun z x h1 h2 => by
    have e : ev z (sq x) = (ev z x + 2) ^ 2 / 2 - 3 := by simp [sq]; ring
    rw [e, abs_lt]
    exact ⟨⟨by nlinarith, by nlinarith⟩, rfl, by linarith, by linarith⟩
  refine Ad.trans (Ad.sqr (p := C (2 / 3)) (r := sq (C (2 / 3))) (by simp [hB]) fun z hz => sr z _ (by simp) (by simp)) ?_
  refine Ad.trans (Ad.sqr (p := x1) (r := sq x1) (by simp) fun z hz => sr z _ ?_ ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; simp [x1, hu]; linarith
  · obtain ⟨a, b⟩ := rp z hz; simp [x1, hu]; linarith
  refine Ad.trans (Ad.sqr (p := x2) (r := sq x2) (by simp) fun z hz => sr z _ ?_ ?_) ?_
  · obtain ⟨a, b⟩ := rq z hz; simp [x2, hv]; linarith
  · obtain ⟨a, b⟩ := rq z hz; simp [x2, hv]; linarith
  refine Ad.trans (Ad.sqr (p := x3) (r := sq x3) (by simp) fun z hz => sr z _ ?_ ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; obtain ⟨a', b'⟩ := rq z hz; simp [x3, x1, hu, hv]; linarith
  · obtain ⟨a, b⟩ := rp z hz; obtain ⟨a', b'⟩ := rq z hz; simp [x3, x1, hu, hv]; linarith
  refine Ad.trans (Ad.sub (p := sq x3) (q := sq x1) (r := d1) (by simp) (by simp) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := rp z hz; obtain ⟨a', b'⟩ := rq z hz
    have ab := mul_pos a a'
    have e : ev z d1 = 1 / 3000 * ev z q * (8 / 3) + 1 / 9000000 * (ev z p * ev z q) + 1 / 18000000 * ev z q ^ 2 := by simp [d1, sq, x3, x1, hu, hv]; ring
    refine ⟨⟨?_, ?_⟩, by simp [d1]⟩
    · rw [e]; positivity
    · rw [e]; nlinarith
  refine Ad.trans (Ad.sub (p := sq x2) (q := sq (C (2 / 3))) (r := d2) (by simp) (by simp) fun z hz => ?_) ?_
  · obtain ⟨a', b'⟩ := rq z hz
    have e : ev z d2 = 1 / 3000 * ev z q * (8 / 3) + 1 / 18000000 * ev z q ^ 2 := by simp [d2, sq, x2, hv]; ring
    refine ⟨⟨?_, ?_⟩, by simp [d2]⟩
    · rw [e]; positivity
    · rw [e]; nlinarith
  have r3 : ∀ z ∈ Cu ι, 0 < ev z p * ev z q ∧ ev z p * ev z q < 1 := fun z hz => ⟨mul_pos (rp z hz).1 (rq z hz).1, (mul_lt_of_lt_one_left (rq z hz).1 (rp z hz).2).trans (rq z hz).2⟩
  refine Ad.trans (Ad.sub (p := d1) (q := d2) (r := d3) (by simp) (by simp) fun z hz => ?_) ?_
  · obtain ⟨a, b⟩ := r3 z hz
    refine ⟨by rw [eq3]; constructor <;> linarith, by simp [d3]⟩
  refine Ad.trans (Ad.mul (p := d3) (by simp) (fun z hz => by rw [eq3]; linarith [(r3 z hz).1]) 3000 (by norm_num) fun z hz => by rw [eq3]; push_cast; linarith [(r3 z hz).2]) ?_
  exact Ad.mul (p := w1) (by simp [w1]) (fun z hz => by simp only [w1, ev_mul, ev_C, eq3]; push_cast; linarith [(r3 z hz).1]) 3000 (by norm_num) fun z hz => by simp only [w1, ev_mul, ev_C, eq3]; push_cast; linarith [(r3 z hz).2]

/-- the constant a/(3K) -/
theorem Ad.const {F0 : Set (MvPolynomial ι ℚ)} (hA : C (1 / 3) ∈ F0) {a K : ℕ} (h1 : 1 ≤ a) (h2 : a < K) (hK : 2 ≤ K) : Ad F0 (C ((a : ℚ) / (3 * K))) := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have e : (C ((a : ℚ) / (3 * K)) : MvPolynomial ι ℚ) = C (a : ℚ) * C (1 / (3 * (K : ℚ))) := by rw [← C_mul]; congr 1; ring
  rw [e]
  refine Ad.trans (Ad.div (p := C (1 / 3)) (r := C (1 / (3 * (K : ℚ)))) hA hK fun z _ => by simp; field_simp) (Ad.mul (Set.mem_insert _ _) (fun z _ => by simp; positivity) a h1 fun z _ => ?_)
  have : (a : ℝ) < K := by exact_mod_cast h2
  rw [ev_C]; push_cast
  rw [mul_one_div, div_lt_one (by positivity)]; linarith

/-- EVERY POLYNOMIAL, up to one positive rational factor, is a difference of two names: monomials by successive products, denominators cleared, all summands divided by an integer that exceeds the counts -/
theorem names (P : MvPolynomial ι ℚ) : ∃ lam : ℚ, 0 < lam ∧ ∃ p q : MvPolynomial ι ℚ, (∀ z ∈ Cu ι, (0 < ev z p ∧ ev z p < 1 / 2) ∧ (0 < ev z q ∧ ev z q < 1 / 2) ∧ ev z p - ev z q = lam * ev z P) ∧ Ad (Bs ι) p ∧ Ad (Bs ι) q := by
  have hA : (C (1 / 3) : MvPolynomial ι ℚ) ∈ Bs ι := Set.mem_insert _ _
  have hB : (C (2 / 3) : MvPolynomial ι ℚ) ∈ Bs ι := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    let K := c.num.natAbs + 2
    let a := c.num.toNat + 1
    let b := (-c.num).toNat + 1
    have aK : a < K := by omega
    have bK : b < K := by omega
    have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have rg : ∀ (a : ℕ) (z : ι → ℝ), 1 ≤ a → a < K → 0 < ev z (C ((a : ℚ) / (3 * K))) ∧ ev z (C ((a : ℚ) / (3 * K))) < 1 / 2 := fun a z h1 h2 => by
      have a0 : (0 : ℝ) < a := by exact_mod_cast h1
      have a1 : (a : ℝ) < K := by exact_mod_cast h2
      rw [ev_C]; push_cast
      exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
    have lp : (0 : ℚ) < (c.den : ℚ) / (3 * K) := by
      have h1 : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
      have h2 : (0 : ℚ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    refine ⟨(c.den : ℚ) / (3 * K), lp, C ((a : ℚ) / (3 * K)), C ((b : ℚ) / (3 * K)), fun z _ => ⟨rg a z (by omega) aK, rg b z (by omega) bK, ?_⟩, Ad.const hA (by omega) aK (by omega), Ad.const hA (by omega) bK (by omega)⟩
    have e : ((a : ℤ) - b : ℤ) = c.num := by omega
    have e' : (a : ℝ) - b = c.num := by exact_mod_cast e
    have d0 : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
    have c' : (c : ℝ) = c.num / c.den := Rat.cast_def c
    simp only [ev_C]; push_cast
    rw [c', ← e']; field_simp
  | add P1 P2 h1 h2 =>
    obtain ⟨l1, l1p, p1, q1, r1, a1, b1⟩ := h1
    obtain ⟨l2, l2p, p2, q2, r2, a2, b2⟩ := h2
    let n1 := l1.num.toNat
    let n2 := l2.num.toNat
    have n1p : 1 ≤ n1 := by have := Rat.num_pos.2 l1p; omega
    have n2p : 1 ≤ n2 := by have := Rat.num_pos.2 l2p; omega
    have e1 : (l1 : ℝ) = n1 / l1.den := by
      have h : ((n1 : ℤ)) = l1.num := by have := Rat.num_pos.2 l1p; omega
      have h' : (n1 : ℝ) = l1.num := by exact_mod_cast h
      rw [h']; exact Rat.cast_def l1
    have e2 : (l2 : ℝ) = n2 / l2.den := by
      have h : ((n2 : ℤ)) = l2.num := by have := Rat.num_pos.2 l2p; omega
      have h' : (n2 : ℝ) = l2.num := by exact_mod_cast h
      rw [h']; exact Rat.cast_def l2
    let α := n2 * l1.den
    let β := n1 * l2.den
    have α1 : 1 ≤ α := Nat.mul_pos n2p l1.den_pos
    have β1 : 1 ≤ β := Nat.mul_pos n1p l2.den_pos
    let K := α + β + 1
    have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have Ke : (K : ℝ) = α + β + 1 := by simp only [K]; push_cast; ring
    have α0 : (0 : ℝ) < α := by exact_mod_cast α1
    have β0 : (0 : ℝ) < β := by exact_mod_cast β1
    let cb : MvPolynomial ι ℚ → MvPolynomial ι ℚ → MvPolynomial ι ℚ := fun p q => C (α : ℚ) * (C (1 / (K : ℚ)) * p) + C (β : ℚ) * (C (1 / (K : ℚ)) * q)
    have ce : ∀ p q z, ev z (cb p q) = (α * ev z p + β * ev z q) / K := fun p q z => by simp [cb]; field_simp
    have cr : ∀ p q z, 0 < ev z p ∧ ev z p < 1 / 2 → 0 < ev z q ∧ ev z q < 1 / 2 → 0 < ev z (cb p q) ∧ ev z (cb p q) < 1 / 2 := fun p q z hp hq => by
      rw [ce]
      refine ⟨div_pos (add_pos (mul_pos α0 hp.1) (mul_pos β0 hq.1)) K0, ?_⟩
      rw [div_lt_iff₀ K0, Ke]; nlinarith [mul_lt_mul_of_pos_left hp.2 α0, mul_lt_mul_of_pos_left hq.2 β0]
    have ca : ∀ p q, (∀ z ∈ Cu ι, 0 < ev z p ∧ ev z p < 1 / 2) → (∀ z ∈ Cu ι, 0 < ev z q ∧ ev z q < 1 / 2) → Ad (Bs ι) p → Ad (Bs ι) q → Ad (Bs ι) (cb p q) := fun p q hp hq ap aq => by
      have K2 : 2 ≤ K := by omega
      have bd : ∀ (γ : ℕ) (p : MvPolynomial ι ℚ) (z), (γ : ℝ) ≤ K → 0 < ev z p ∧ ev z p < 1 / 2 → (γ : ℝ) * ev z (C (1 / (K : ℚ)) * p) < 1 / 2 := fun γ p z hγ h => by
        have : (γ : ℝ) * ev z (C (1 / (K : ℚ)) * p) = γ * ev z p / K := by simp; field_simp
        rw [this, div_lt_iff₀ K0]; nlinarith [mul_le_mul_of_nonneg_right hγ h.1.le]
      have ps : ∀ (p : MvPolynomial ι ℚ) z, 0 < ev z p → 0 < ev z (C (1 / (K : ℚ)) * p) := fun p z h => by simp; positivity
      refine ap.trans (Ad.trans (aq.up (Set.subset_insert _ _)) ?_)
      refine Ad.trans (Ad.div (p := p) (r := C (1 / (K : ℚ)) * p) (by simp) K2 fun z _ => by rw [ev_mul, ev_C]; push_cast; field_simp) ?_
      refine Ad.trans (Ad.div (p := q) (r := C (1 / (K : ℚ)) * q) (by simp) K2 fun z _ => by rw [ev_mul, ev_C]; push_cast; field_simp) ?_
      refine Ad.trans (Ad.mul (p := C (1 / (K : ℚ)) * p) (by simp) (fun z hz => ps _ _ (hp z hz).1) α α1 fun z hz => by linarith [bd α p z (by rw [Ke]; linarith) (hp z hz)]) ?_
      refine Ad.trans (Ad.mul (p := C (1 / (K : ℚ)) * q) (by simp) (fun z hz => ps _ _ (hq z hz).1) β β1 fun z hz => by linarith [bd β q z (by rw [Ke]; linarith) (hq z hz)]) ?_
      refine Ad.add (p := C (α : ℚ) * (C (1 / (K : ℚ)) * p)) (q := C (β : ℚ) * (C (1 / (K : ℚ)) * q)) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _) (g := 0) (.inl rfl) fun z hz => ?_
      obtain ⟨u, w⟩ := cr p q z (hp z hz) (hq z hz)
      exact ⟨⟨u, by linarith⟩, by simp [cb]⟩
    refine ⟨n1 * n2 / K, ?_, cb p1 p2, cb q1 q2, fun z hz => ⟨cr _ _ z (r1 z hz).1 (r2 z hz).1, cr _ _ z (r1 z hz).2.1 (r2 z hz).2.1, ?_⟩, ca _ _ (fun z hz => (r1 z hz).1) (fun z hz => (r2 z hz).1) a1 a2, ca _ _ (fun z hz => (r1 z hz).2.1) (fun z hz => (r2 z hz).2.1) b1 b2⟩
    · have x1 : (0 : ℚ) < n1 := by exact_mod_cast n1p
      have x2 : (0 : ℚ) < n2 := by exact_mod_cast n2p
      have x3 : (0 : ℚ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    · have u1 := (r1 z hz).2.2
      have u2 := (r2 z hz).2.2
      have d1 : (l1.den : ℝ) ≠ 0 := by exact_mod_cast l1.den_pos.ne'
      have d2 : (l2.den : ℝ) ≠ 0 := by exact_mod_cast l2.den_pos.ne'
      rw [e1, div_mul_eq_mul_div, eq_div_iff d1] at u1
      rw [e2, div_mul_eq_mul_div, eq_div_iff d2] at u2
      rw [ce, ce, ← sub_div, ev_add]; push_cast
      rw [div_mul_eq_mul_div]; congr 1
      simp only [α, β]; push_cast
      linear_combination (n2 : ℝ) * u1 + (n1 : ℝ) * u2
  | mul_X P i h =>
    obtain ⟨l, lp, p, q, r, a, b⟩ := h
    have hX : (MvPolynomial.X i : MvPolynomial ι ℚ) ∈ Bs ι := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have rX : ∀ z ∈ Cu ι, 0 < ev z (MvPolynomial.X i) ∧ ev z (MvPolynomial.X i) < 1 := fun z hz => by rw [ev_X]; exact hz i
    have pr : ∀ p, (∀ z ∈ Cu ι, 0 < ev z p ∧ ev z p < 1 / 2) → Ad (Bs ι) p → Ad (Bs ι) (p * MvPolynomial.X i) := fun p hp ap =>
      ap.trans (Ad.prod (Set.mem_insert_of_mem _ hB) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hX) (fun z hz => ⟨(hp z hz).1, by linarith [(hp z hz).2]⟩) rX)
    have bd : ∀ p z, z ∈ Cu ι → 0 < ev z p ∧ ev z p < 1 / 2 → 0 < ev z (p * MvPolynomial.X i) ∧ ev z (p * MvPolynomial.X i) < 1 / 2 := fun p z hz h => by
      rw [ev_mul]; exact ⟨mul_pos h.1 (rX z hz).1, by nlinarith [(rX z hz).1, (rX z hz).2, h.1, h.2]⟩
    refine ⟨l, lp, p * MvPolynomial.X i, q * MvPolynomial.X i, fun z hz => ⟨bd p z hz (r z hz).1, bd q z hz (r z hz).2.1, ?_⟩, pr p (fun z hz => (r z hz).1) a, pr q (fun z hz => (r z hz).2.1) b⟩
    rw [ev_mul, ev_mul, ev_mul, ← sub_mul, (r z hz).2.2]; ring

/-- the names for a list of equations c = 0: c = 0 iff p = q iff q + a = r, with the common output r = p + a -/
theorem outputs [Fintype ι] (Cs : List (MvPolynomial ι ℚ)) : ∃ F : Set (MvPolynomial ι ℚ), Bs ι ⊆ F ∧ Good F ∧ ∀ c ∈ Cs, ∃ q ∈ F, ∃ r ∈ F, ∃ l : ℚ, l ≠ 0 ∧ r - (q + C (1 / 3)) = C l * c := by
  induction Cs with
  | nil => exact ⟨Bs ι, le_rfl, start, by simp⟩
  | cons c Cs ih =>
    obtain ⟨F, h1, h2, h3⟩ := ih
    obtain ⟨l, l0, p, q, hr, ap, aq⟩ := names c
    have ar : Ad (insert p (Bs ι)) (p + C (1 / 3)) := Ad.add (p := p) (q := C (1 / 3)) (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (g := 0) (.inl rfl) fun z hz => by
      have := (hr z hz).1
      simp; constructor <;> linarith
    have s1 : F ⊆ insert (p + C (1 / 3)) (insert p (insert q F)) := fun x hx => by simp [hx]
    refine ⟨_, h1.trans s1, ar _ (Set.insert_subset_insert (h1.trans (Set.subset_insert _ _))) (ap _ (h1.trans (Set.subset_insert _ _)) (aq F h1 h2)), fun d hd => ?_⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · refine ⟨q, by simp, _, Set.mem_insert _ _, l, l0.ne', cube_id fun z hz => ?_⟩
      rw [ev_mul, ev_C, ← (hr z hz).2.2]; simp [ev]
    · obtain ⟨q, hq, r, hr, h⟩ := h3 d hd
      exact ⟨q, s1 hq, r, s1 hr, h⟩

/-- THE EQUATIONS c = 0 OVER EVERY ℚ-ALGEBRA as a system of sums and squares -/
theorem systemR [Fintype ι] (Cs : List (MvPolynomial ι ℚ)) :
    ∃ (n : ℕ) (L : List (Fin n × Fin n × Fin n × ℕ)) (Q : List (Fin n × Fin n)) (X : Fin n → MvPolynomial ι ℚ) (e : ι → Fin n),
      (∀ r ∈ L, r.2.2.2 = 0 ∨ r.2.2.2 = 1) ∧ (∀ i, X (e i) = MvPolynomial.X i) ∧
      (∀ z ∈ Cu ι, (∀ j, 0 < ev z (X j) ∧ ev z (X j) < 1) ∧ ∀ r ∈ Q, |ev z (X r.1) - 2 / 3| < 1 / 1000) ∧
      (∀ (A : Type) [CommRing A] [Algebra ℚ A] (z : ι → A), (∀ c ∈ Cs, aeval z c = 0) → Lin (fun j => aeval z (X j)) L ∧ Sqr (fun j => aeval z (X j)) Q) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : Fin n → A), Lin x L → Sqr x Q → (∀ c ∈ Cs, aeval (fun i => x (e i)) c = 0) ∧ ∀ j, x j = aeval (fun i => x (e i)) (X j) := by
  classical
  obtain ⟨F, h1, ⟨ν, _, X, e, L, Q, P, c⟩, h3⟩ := outputs Cs
  obtain ⟨ja, ha⟩ := c _ (h1 (Set.mem_insert _ _))
  choose! q hq r hr l l0 hc using h3
  have : Nonempty ν := ⟨ja⟩
  choose! ix hix using c
  let σ := Fintype.equivFin ν
  let L3 : List (ν × ν × ν × ℕ) := Cs.map fun d => (ix (q d), ja, ix (r d), 0)
  have l3 : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (z : ι → A), Lin (fun j => aeval z (X j)) L3 ↔ ∀ d ∈ Cs, aeval z d = 0 := fun A _ _ z => by
    have k : ∀ d ∈ Cs, (aeval z (X (ix (q d))) + aeval z (X ja) = aeval z (X (ix (r d))) + ((0 : ℕ) : A) ↔ aeval z d = 0) := fun d hd => by
      have k1 := aev_id z (hc d hd)
      rw [map_sub, map_add, map_mul, aeval_C _ (l d)] at k1
      rw [hix _ (hq d hd), hix _ (hr d hd), ha, Nat.cast_zero, add_zero, eq_comm, ← sub_eq_zero, k1]
      exact ((IsUnit.mk0 _ (l0 d hd)).map (algebraMap ℚ A)).mul_right_eq_zero
    refine ⟨fun h d hd => (k d hd).1 (h _ (List.mem_map.2 ⟨d, hd, rfl⟩)), fun h s hs => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hs
    exact (k d hd).2 (h d hd)
  have so : ∀ (A : Type) [CommRing A] (x : Fin (Fintype.card ν) → A), (Lin x ((L ++ L3).map fun r => (σ r.1, σ r.2.1, σ r.2.2.1, r.2.2.2)) ↔ Lin (fun j => x (σ j)) L ∧ Lin (fun j => x (σ j)) L3) ∧
      (Sqr x (Q.map fun r => (σ r.1, σ r.2)) ↔ Sqr (fun j => x (σ j)) Q) := fun A _ x => by
    constructor
    · constructor
      · intro h
        exact ⟨fun r hr => h _ (List.mem_map.2 ⟨r, List.mem_append_left _ hr, rfl⟩), fun r hr => h _ (List.mem_map.2 ⟨r, List.mem_append_right _ hr, rfl⟩)⟩
      · rintro ⟨h, h'⟩ s hs
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
        rcases List.mem_append.1 hr with hr | hr; exacts [h r hr, h' r hr]
    · constructor
      · intro h r hr; exact h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
      · rintro h s hs
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
        exact h r hr
  refine ⟨Fintype.card ν, (L ++ L3).map fun r => (σ r.1, σ r.2.1, σ r.2.2.1, r.2.2.2), Q.map fun r => (σ r.1, σ r.2), fun j => X (σ.symm j), fun i => σ (e i), fun s hs => ?_, fun i => by simp [P.coord], fun z hz => ⟨fun j => P.pos z hz _, fun s hs => ?_⟩, fun A _ _ z h => ?_, fun A _ _ x h h' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    rcases List.mem_append.1 hr with hr | hr
    · exact P.g01 r hr
    · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hr; exact .inl rfl
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    simp only [σ.symm_apply_apply]; exact P.near z hz r hr
  · rw [(so A _).1, (so A _).2]
    simp only [σ.symm_apply_apply]
    exact ⟨⟨(P.eqs z).1, (l3 A z).2 h⟩, (P.eqs z).2⟩
  · obtain ⟨b, b'⟩ := (so A x).1.1 h
    have d := (so A x).2.1 h'
    have u := P.uniq A (fun j => x (σ j)) b d
    refine ⟨(l3 A _).1 ?_, fun j => by have := u (σ.symm j); rwa [σ.apply_symm_apply] at this⟩
    have : (fun j => aeval (fun i => x (σ (e i))) (X j)) = fun j => x (σ j) := funext fun j => (u j).symm
    rw [this]; exact b'

end PT4.SumSq
