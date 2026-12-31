/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SlackRing.Points

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Maps of rings with points, and the isomorphism of two rings from a natural bijection

=== SOURCE
Section A.10, the part "The isomorphism": a map from (B_I, S) to (R, Ω) is the same as a list y in R^n with g_i(y) = 0 for all i, and in the same way a map from (A_P, M(P)) to (R, Ω) is the same as a matrix over (R, Ω). So a bijection of these sets that is compatible with the maps of rings with points comes from an isomorphism of the rings.

=== HAND PROOF
Let C = ℚ[x]/(W), let S be a set of real points of C, and let At S be C with all elements inverted that have no zero on S.
(1) `Pnt.hom`: a list z over (A, Ω) satisfies the equations W and has at each p in Ω the values of a point of S. It gives a homomorphism C → A. An element without a zero on S goes to an element that is not 0 at any p, so to a unit, and the homomorphism extends to At S. `hom_ext_gen`: it is determined by the images of the variables. `Pnt.ofHom`: conversely.
(2) `NatBij.iso`: let F be a bijection for each (A, Ω), compatible with the maps. The generic list of At S goes to a list of At S' type over At S, that is, to α : At S' → At S; the generic list of At S' is the image of a list over At S', which gives β : At S → At S'. The bijection takes the list of a map φ from At S to the list of φ ∘ α. For φ = β this gives β ∘ α = id. Then α ∘ β and id both go to α, so α ∘ β = id.
(3) α takes the points of S to the points of S' and β the points of S' to those of S, so the isomorphism identifies the points.

=== STATEMENTS
`Fam` (a family of sets of lists), `NatBij` (a bijection for each ring with points, compatible with maps), `NatBij.trans`, `Pnt`, `Pnt.hom`, `hom_ext_gen`, `Pnt.ofHom`, **`NatBij.iso`**.
FIDELITY. The rings with points are `RealPointed A Ω` with A a commutative ℚ-algebra; a map from (A, Ω) to (B, Ω') is a ring homomorphism g with p ∘ g in Ω for all p in Ω'. Each ring homomorphism of ℚ-algebras is a homomorphism of ℚ-algebras. All rings here are in `Type`; the rings A_P and B_I are.
-/

open MvPolynomial PT4.SlackRing PT4.LocSch

namespace PT4.PrintedJ

/-- a family of sets of lists with the names σ, one for each ring A with a set Ω of real points -/
abbrev Fam (σ : Type) := ∀ (A : Type) [CommRing A] [Algebra ℚ A], Set (A →+* ℝ) → (σ → A) → Prop

/-- A BIJECTION OF TWO FAMILIES FOR ALL RINGS WITH POINTS, COMPATIBLE WITH THE MAPS OF RINGS WITH POINTS -/
structure NatBij {σ σ' : Type} (P : Fam σ) (P' : Fam σ') where
  /-- the bijection for (A, Ω) -/
  toFun : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)), RealPointed A Ω → {z : σ → A // P A Ω z} ≃ {w : σ' → A // P' A Ω w}
  nat : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (H : RealPointed A Ω) (B : Type) [CommRing B] [Algebra ℚ B] (Ω' : Set (B →+* ℝ)) (H' : RealPointed B Ω') (g : A →+* B),
    (∀ p ∈ Ω', p.comp g ∈ Ω) → ∀ (z : {z : σ → A // P A Ω z}) (hz : P B Ω' fun i => g (z.1 i)), (toFun B Ω' H' ⟨_, hz⟩).1 = fun j => g ((toFun A Ω H z).1 j)

namespace NatBij

variable {σ σ' σ'' : Type} {P : Fam σ} {P' : Fam σ'} {P'' : Fam σ''}

/-- the composition; the middle family is closed under the maps -/
def trans (F : NatBij P P') (G : NatBij P' P'') (cl : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (B : Type) [CommRing B] [Algebra ℚ B] (Ω' : Set (B →+* ℝ)) (g : A →+* B),
    (∀ p ∈ Ω', p.comp g ∈ Ω) → ∀ z, P' A Ω z → P' B Ω' fun i => g (z i)) : NatBij P P'' where
  toFun A _ _ Ω H := (F.toFun A Ω H).trans (G.toFun A Ω H)
  nat A _ _ Ω H B _ _ Ω' H' g hg z hz := by
    have e := F.nat A Ω H B Ω' H' g hg z hz
    have k := cl A Ω B Ω' g hg _ (F.toFun A Ω H z).2
    have e' : F.toFun B Ω' H' ⟨_, hz⟩ = ⟨_, k⟩ := Subtype.ext e
    show (G.toFun B Ω' H' (F.toFun B Ω' H' ⟨_, hz⟩)).1 = _
    rw [e']; exact G.nat A Ω H B Ω' H' g hg _ k

/-- the same bijection for families that are equal -/
def congr {Q : Fam σ} {Q' : Fam σ'} (F : NatBij P P') (h : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) z, Q A Ω z ↔ P A Ω z) (h' : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) z, P' A Ω z ↔ Q' A Ω z) : NatBij Q Q' where
  toFun A _ _ Ω H := ((Equiv.subtypeEquivRight fun z => h A Ω z).trans (F.toFun A Ω H)).trans (Equiv.subtypeEquivRight fun z => h' A Ω z)
  nat A _ _ Ω H B _ _ Ω' H' g hg z hz := F.nat A Ω H B Ω' H' g hg ⟨z.1, (h A Ω _).1 z.2⟩ ((h B Ω' _).1 hz)

end NatBij

section points

variable {σ : Type} {W : Set (MvPolynomial σ ℚ)} (S : Set (CW W →ₐ[ℚ] ℝ))

/-- THE LISTS OVER (A, Ω) of the equations W and the set S of real points -/
structure Pnt (A : Type) [CommRing A] [Algebra ℚ A] (Ω : Set (A →+* ℝ)) (z : σ → A) : Prop where
  zero : ∀ f ∈ W, aeval z f = 0
  pts : ∀ p ∈ Ω, ∃ x ∈ S, ∀ i, x (mkW W (X i)) = p (z i)

/-- the points of the localized ring -/
def PtS : Set (At S →+* ℝ) := {q | ∃ (p : CW W →ₐ[ℚ] ℝ) (hp : p ∈ S), q = atPt S p hp}

/-- the image of the variable i in the localized ring -/
noncomputable def gen (i : σ) : At S := algebraMap (CW W) (At S) (mkW W (X i))

variable {S}
variable {A : Type} [CommRing A] [Algebra ℚ A] {Ω : Set (A →+* ℝ)}

/-- a homomorphism from the localized ring is determined by the images of the variables -/
theorem hom_ext_gen {B : Type} [CommRing B] {χ χ' : At S →+* B} (h : ∀ i, χ (gen S i) = χ' (gen S i)) : χ = χ' := by
  refine IsLocalization.ringHom_ext (NoZero S) (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun q => ?_) fun i => h i))
  exact congrFun (congrArg DFunLike.coe (Subsingleton.elim ((χ.comp (algebraMap (CW W) (At S))).comp ((mkW W : MvPolynomial σ ℚ →+* CW W).comp C)) ((χ'.comp (algebraMap (CW W) (At S))).comp ((mkW W : MvPolynomial σ ℚ →+* CW W).comp C)))) q

/-- A LIST OVER (A, Ω) GIVES A MAP OF RINGS WITH POINTS -/
theorem Pnt.hom (H : RealPointed A Ω) {z : σ → A} (h : Pnt S A Ω z) : ∃ χ : At S →+* A, (∀ i, χ (gen S i) = z i) ∧ ∀ p ∈ Ω, p.comp χ ∈ PtS S := by
  let c : CW W →ₐ[ℚ] A := Ideal.Quotient.liftₐ _ (aeval z) fun f hf => by
    refine Submodule.span_induction (p := fun f _ => aeval z f = 0) (fun f hf => h.zero f hf) (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
  have cg : ∀ i, c (mkW W (X i)) = z i := fun i => aeval_X z i
  have cp : ∀ (p : A →+* ℝ) (x : CW W →ₐ[ℚ] ℝ), (∀ i, x (mkW W (X i)) = p (z i)) → ∀ a, p (c a) = x a := fun p x e a => by
    obtain ⟨f, rfl⟩ := mkW_surj a
    induction f using MvPolynomial.induction_on with
    | C q => rw [show mkW W (C q) = algebraMap ℚ _ q from (mkW W).commutes q, AlgHom.commutes, AlgHom.commutes]; exact congrFun (congrArg DFunLike.coe (Subsingleton.elim (p.comp (algebraMap ℚ A)) (algebraMap ℚ ℝ))) q
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, map_mul, map_mul, hf, cg, e]
  let χ : At S →+* A := IsLocalization.lift (M := NoZero S) (g := c.toRingHom) fun y => H.unit _ fun p hp => by
    obtain ⟨x, hx, e⟩ := h.pts p hp
    show p (c y) ≠ 0
    rw [cp p x e]; exact y.2 x hx
  have χa : ∀ a, χ (algebraMap _ _ a) = c a := fun a => IsLocalization.lift_eq _ a
  refine ⟨χ, fun i => (χa _).trans (cg i), fun p hp => ?_⟩
  obtain ⟨x, hx, e⟩ := h.pts p hp
  exact ⟨x, hx, hom_ext_gen fun i => by
    show p (χ (gen S i)) = atPt S x hx (algebraMap _ _ _)
    rw [atPt_alg, e]; exact congrArg p ((χa _).trans (cg i))⟩

/-- A MAP OF RINGS WITH POINTS GIVES A LIST -/
theorem Pnt.ofHom {χ : At S →+* A} (h : ∀ p ∈ Ω, p.comp χ ∈ PtS S) : Pnt S A Ω fun i => χ (gen S i) where
  zero f hf := by
    let c : MvPolynomial σ ℚ →+* A := (χ.comp (algebraMap (CW W) (At S))).comp (mkW W : MvPolynomial σ ℚ →+* CW W)
    have k : ((aeval fun i => χ (gen S i) : MvPolynomial σ ℚ →ₐ[ℚ] A) : MvPolynomial σ ℚ →+* A) = c :=
      MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => aeval_X _ i
    have e : aeval (fun i => χ (gen S i)) f = χ (algebraMap _ _ (mkW W f)) := congrFun (congrArg DFunLike.coe k) f
    rw [e, mkW_zero.2 (Ideal.subset_span hf), map_zero, map_zero]
  pts p hp := by
    obtain ⟨x, hx, e⟩ := h p hp
    exact ⟨x, hx, fun i => by have := congrFun (congrArg DFunLike.coe e) (gen S i); rw [show gen S i = algebraMap _ _ _ from rfl, atPt_alg] at this; exact this.symm⟩

variable {σ' : Type} {W' : Set (MvPolynomial σ' ℚ)} {S' : Set (CW W' →ₐ[ℚ] ℝ)}

/-- **THE ISOMORPHISM OF THE RINGS** of two systems whose lists over all rings with points correspond, compatibly with the maps; it identifies the points -/
theorem NatBij.iso (hS : S.Nonempty) (hS' : S'.Nonempty) (F : NatBij (Pnt S) (Pnt S')) : ∃ φ : At S' ≃ₐ[ℚ] At S, PtIso φ ∧
    ∀ (H : RealPointed (At S) (PtS S)) (h : Pnt S (At S) (PtS S) (gen S)) j, φ (gen S' j) = (F.toFun _ _ H ⟨_, h⟩).1 j := by
  have H : RealPointed (At S) (PtS S) := at_realPointed S hS
  have H' : RealPointed (At S') (PtS S') := at_realPointed S' hS'
  have h1 : Pnt S (At S) (PtS S) (gen S) := Pnt.ofHom (χ := RingHom.id _) fun p hp => by rwa [RingHom.comp_id]
  have h1' : Pnt S' (At S') (PtS S') (gen S') := Pnt.ofHom (χ := RingHom.id _) fun p hp => by rwa [RingHom.comp_id]
  obtain ⟨α, αg, αp⟩ := Pnt.hom H (F.toFun _ _ H ⟨_, h1⟩).2
  obtain ⟨β, βg, βp⟩ := Pnt.hom H' ((F.toFun _ _ H').symm ⟨_, h1'⟩).2
  have βα : ∀ x, β (α x) = x := fun x => by
    have k := Pnt.ofHom (S := S) βp
    have e := F.nat _ _ H _ _ H' β βp ⟨_, h1⟩ k
    have e2 : (⟨fun i => β (gen S i), k⟩ : {z // Pnt S (At S') (PtS S') z}) = (F.toFun _ _ H').symm ⟨_, h1'⟩ := Subtype.ext (funext βg)
    rw [e2, Equiv.apply_symm_apply] at e
    have : β.comp α = RingHom.id _ := hom_ext_gen fun j => by
      show β (α _) = gen S' j
      rw [αg]; exact (congrFun e j).symm
    exact congrFun (congrArg DFunLike.coe this) x
  have αβ : ∀ x, α (β x) = x := fun x => by
    have p1 : ∀ p ∈ PtS S, p.comp (α.comp β) ∈ PtS S := fun p hp => by rw [← RingHom.comp_assoc]; exact βp _ (αp p hp)
    have k := Pnt.ofHom (S := S) p1
    have e := F.nat _ _ H _ _ H (α.comp β) p1 ⟨_, h1⟩ k
    have e2 : (⟨_, k⟩ : {z // Pnt S (At S) (PtS S) z}) = ⟨_, h1⟩ := (F.toFun _ _ H).injective (Subtype.ext (by
      rw [e]; funext j
      show α (β _) = _
      rw [← αg, βα]))
    have : α.comp β = RingHom.id _ := hom_ext_gen fun i => congrFun (congrArg Subtype.val e2) i
    exact congrFun (congrArg DFunLike.coe this) x
  have c : ∀ q : ℚ, α (algebraMap ℚ _ q) = algebraMap ℚ _ q := fun q => congrFun (congrArg DFunLike.coe (Subsingleton.elim (α.comp (algebraMap ℚ _)) (algebraMap ℚ _))) q
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom α β (RingHom.ext αβ) (RingHom.ext βα)) c, ⟨fun x h => ?_, fun x h => ?_⟩, fun _ _ j => αg j⟩
  · obtain ⟨y, hy, e⟩ := αp _ ⟨x, h, rfl⟩
    exact ⟨y, hy, fun r => congrFun (congrArg DFunLike.coe e) r⟩
  · obtain ⟨y, hy, e⟩ := βp _ ⟨x, h, rfl⟩
    exact ⟨y, hy, fun r => by
      have := congrFun (congrArg DFunLike.coe e) (α r)
      show atPt S y hy (α r) = _
      rw [← this]; show atPt S' x h (β (α r)) = _; rw [βα]⟩

end points

end PT4.PrintedJ
