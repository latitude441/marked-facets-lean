/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.WindowStarC

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_start_star. The facts on Φ that the proof uses (`StarPoly`: the signs of the p_i at the vertices, the vertices generate the cone, each vertex is the only minimum of a linear function, no facet is contained in another one, each facet has two vertices) follow from the star (`vert_poly`). They rest on the theorem `PT4.Dm.starVert`. Then the proof of `st_start` applies.

st_onecut_star. For all m near those of the star the facts `StarPoly` hold (`vtx_poly`): the vertices of a simple polytope move continuously with the facets and keep their table (`PT4.Dm.starVert`), and F m ν is the vertex because it is the only point on its facets (`StarPoly.uniq`). Also K_0 + s_i > 0. Then the proof of `st_onecut` applies.

st_thin_star. The coordinates give the parameter λ^1 (`Frame.coord`). The facts on the polytope Φ and the continuity of its vertices follow from the star (`vtx_poly`, by the `PT4.Dm.starVert`). The coefficient of p^0_i at c is positive, because the point c = 1, f = 0 is an inner point of Φ and h^0 is 0 there. Now all choices are made in the order of the paper, and the facts of the window hold near the start values (`win_start`, `win_open`). Then `st_thin` applies at each (p',G') near the start values.

=== STATEMENTS
* st_start_star : IN WORDS. Let λ^1 = (m^i,s_i) be the parameter of a star, f_ν the vertices of its polytope Φ, and ε > 0. For suitable rational ϰ, δ, K_0, γ > 0 all claims of the step hold at λ^1 and the start values of G (`StartOK`: the list B is near w_0, the segments [q_0,r_i] are near q_0, the signs at q_0 and r_i, and each open set O_b contains a point with |x| near 1, z near 0, s_j near 1/2). Note: `StarCoord m s` says that h = -t and p_i = c + m^i·f + s_i t are a star in the sense, that Φ lies in c > 0, and that s_i > 0 and m^i_1 ≠ 0; this is (eq:starcoord) with the choices of the paper, and such coordinates exist for each star (`frame_ex`). `IsVert m f` says that f lists the extreme points of the slice {f : 1 + m^i·f ≥ 0} of Φ, each once. The vertex ν is on the facet i if 1 + m^i·f_ν = 0 (`onf`). No fact on polytopes is a hypothesis.
* st_onecut_star : At and near the start values each vertex form of x(λ,G) is 0 at most at one g_i. Note: La = (m^i,s_i) is the parameter λ^1 of the star. F are the vertices as functions of the m^i (`IsVtx`): at the star they list the vertices of Φ, each once, and near the star F m ν is on the facets i that contain ν. Such an F exists. The numbers ϰ, δ, K_0 are positive; γ is small; the pins of the list are any finite list of pins. The hypotheses on ϰ, δ, K_0 are weaker than in the paper.
* st_thin_pins : `st_thin_star` with the facts on the polytope as hypotheses and d = r + 4 pins for each element of B
* st_thin_star : Let p^0 be a list of forms and c(p) a function that is continuous near p^0, such that h^0 with p^0_i + c_i(p^0) h^0 is a star (the hypothesis of Theorem thm:host). Then there are H_0, rational ϰ, δ, K_0, γ > 0, a number n_*, d = r + 4 rational pins with independent vectors for each element of the list B, and rational rim numbers, such that for all large K there is a neighbourhood of the start values (p^0,G^0) with this property. If (p',G') is in it, G'(q_0) = 0, and the set of the independent subsets of x(λ~(p),G) is constant near (p',G') with G(q_0) = 0, then the pattern of x(λ,G') is constant for all λ near λ' = λ~(p'). Note: `IsStar` is the definition of a star. `Frame B h^0 p` lists the choices of the paper for the coordinates; they exist for each star (`frame_ex`). `IsVtx` lists the vertices f_ν as functions of the m^i; they exist. The continuity of c near p^0 is a hypothesis of Theorem thm:host. The rim rows R_k are those of the paper (`RimRows`, different numbers; they exist by `rim_ex`). N is any positive integer, for example 12 times the denominators of the R_k. `lamt B c p` is λ~(p), the parameter of (h^0; p + c(p) h^0). The rationality of the coordinates B is not used and not stated. The window facts (W1), (W2) and |x - x_0| < 1/n_* of (W4) are in the conclusion (`WinAt`).
-/

/-! # Marked facet steps: star window

An extract of a larger file: this file holds only the declarations that the theorems of the paper use. -/

open Module Filter Topology

namespace PaperM

open PT4.Dim (F5 FF)

/--
IN WORDS. Let λ^1 = (m^i,s_i) be the parameter of a star, f_ν the vertices of its polytope Φ, and ε > 0. For suitable rational ϰ, δ, K_0, γ > 0 all claims of the step hold at λ^1 and the start values of G (`StartOK`: the list B is near w_0, the segments [q_0,r_i] are near q_0, the signs at q_0 and r_i, and each open set O_b contains a point with |x| near 1, z near 0, s_j near 1/2).
HAND PROOF. The facts on Φ that the proof uses (`StarPoly`: the signs of the p_i at the vertices, the vertices generate the cone, each vertex is the only minimum of a linear function, no facet is contained in another one, each facet has two vertices) follow from the star (`vert_poly`). They rest on the theorem `PT4.Dm.starVert`. Then the proof of `st_start` applies.
FIDELITY. `StarCoord m s` says that h = -t and p_i = c + m^i·f + s_i t are a star in the sense (`isStar_dot`), that Φ lies in c > 0, and that s_i > 0 and m^i_1 ≠ 0; this is (eq:starcoord) with the choices of the paper, and such coordinates exist for each star (`frame_ex`). `IsVert m f` says that f lists the extreme points of the slice {f : 1 + m^i·f ≥ 0} of Φ, each once. The vertex ν is on the facet i if 1 + m^i·f_ν = 0 (`onf`). No fact on polytopes is a hypothesis. -/
theorem st_start_star {r : ℕ} {I V : Type} [Fintype I] [Fintype V] {m : I → FV r} {s : I → ℝ} (S : StarCoord m s) {f : V → FV r} (H : IsVert m f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ka δ K0 γ : ℚ, 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ StartOK ε ka δ K0 γ (onf m f) m s f (BB ka δ K0 f (fun i => (m i, s i)) (G0 ka δ K0 γ (onf m f) f fun i => (m i, s i))) :=
  st_start (vert_poly S H) S.m1 hε

/-- at and near the start values each vertex form of x(λ,G) is 0 at most at one g_i.
HAND PROOF. For all m near those of the star the facts `StarPoly` hold (`vtx_poly`): the vertices of a simple polytope move continuously with the facets and keep their table (`PT4.Dm.starVert`), and F m ν is the vertex because it is the only point on its facets (`StarPoly.uniq`). Also K_0 + s_i > 0. Then the proof of `st_onecut` applies.
FIDELITY. la = (m^i,s_i) is the parameter λ^1 of the star. F are the vertices as functions of the m^i (`IsVtx`): at the star they list the vertices of Φ, each once, and near the star F m ν is on the facets i that contain ν. Such an F exists (`vtx_ex`). The numbers ϰ, δ, K_0 are positive; γ is small; the pins of the list are any finite list of pins. The hypotheses on ϰ, δ, K_0 are weaker than in the paper. -/
theorem st_onecut_star {r : ℕ} {I V J : Type} [Fintype I] [Fintype V] [Finite J] (D : LD r (V ⊕ I) J) (hn : 1 ≤ D.n) (hH : 1 ≤ D.H0) (hk : 0 < D.ka) (hd : 0 < D.δ) (hK : 0 < D.K0) {la : I → FV r × ℝ}
    (S : StarCoord (fun i => (la i).1) fun i => (la i).2) {F : (I → FV r) → V → FV r} (H : IsVtx (fun i => (la i).1) F) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ᶠ x : (I → FV r × ℝ) × (I → FF r) in 𝓝 (la, G0 D.ka D.δ D.K0 γ (onf (fun i => (la i).1) (F fun i => (la i).1)) (F fun i => (la i).1) la), (∀ i, evq (x.2 i) = 0) →
      ∀ ψ : FF r →ₗ[ℝ] ℝ, IsVF (xL D F x.1 x.2) ψ → ∀ i k, ψ (xL D F x.1 x.2 (.inr (.inr i))) = 0 → ψ (xL D F x.1 x.2 (.inr (.inr k))) = 0 → i = k :=
  st_onecut D hn hH hk.ne' hd.ne' ((vtx_poly S H).mono fun _ h => h.1) fun i => by have := S.spos i; linarith

section last

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : E ≃ₗ[ℝ] ℝ × FV r × ℝ) {I V : Type}

/-- `st_thin_star` with the facts on the polytope as hypotheses and d = r + 4 pins for each element of B -/
theorem st_thin_pins [Fintype V] [Finite I] {ρ : ℝ} {R : RP r → ℝ} (hR : RimRows ρ R) (iR : Function.Injective R) {N : ℕ} (hN : 0 < N) {inc : V → I → Prop} {F : (I → FV r) → V → FV r}
    {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p0 : I → E →L[ℝ] ℝ} (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p) (hp : ∀ i, 0 < p0 i (B.symm (1, 0, 0)))
    (hF : ∀ᶠ m in 𝓝 (fun i => (lamt B c p0 i).1), StarPoly m (F m) inc) (hFc : ∀ᶠ m in 𝓝 (fun i => (lamt B c p0 i).1), ContinuousAt F m) (h1 : ∀ i, (lamt B c p0 i).1.1 0 ≠ 0) :
    ∃ (H0 n : ℕ) (ka δ K0 γ : ℚ) (x0 z0 : (V ⊕ I) × Fin (r + 4) → ℚ) (s0 : (V ⊕ I) × Fin (r + 4) → Fin r → ℚ) (ξ : (V ⊕ I) × Fin (r + 4) → Fin (r + 2) → RP r → ℚ), 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ 2 ≤ n ∧ N ∣ n ∧ (∀ a, ∃ k : ℤ, (n : ℚ) * x0 a = N * k) ∧
      (∀ a, LinearIndependent ℝ fun t : Fin (r + 4) => pvec ((x0 (a, t) : ℝ), (z0 (a, t) : ℝ), fun l => (s0 (a, t) l : ℝ))) ∧
      ∀ᶠ K : ℝ in atTop, ∀ D : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)), D = ⟨ka, δ, K0, K, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩ → D.Fix ∧
        ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G0 ka δ K0 γ inc (F fun i => (lamt B c p0 i).1) (lamt B c p0)), (∀ i, evq (y.2 i) = 0) →
          WinAt D (lamt B c y.1) (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          ((∀ᶠ x : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 y, (∀ i, evq (x.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
            LinearIndependent ℝ (fun u : S => xL D F (lamt B c x.1) x.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt B c y.1) y.2 u)) →
          ∀ᶠ la in 𝓝 (lamt B c y.1), SamePat (xL D F la y.2) (xL D F (lamt B c y.1) y.2)) := by
  obtain ⟨b1, b0⟩ := hR.big
  obtain ⟨la0, hla⟩ : ∃ la0, la0 = lamt B c p0 := ⟨_, rfl⟩
  rw [← hla] at hF hFc h1 ⊢
  obtain ⟨H0, H3, HE⟩ := EP_ex r b0.le
  obtain ⟨ε1, e1, hL⟩ := LL_near r
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / (8 * ρ * ((r : ℝ) + 3) ^ 2) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε1 (min d (1 / 16)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact lt_min e1 (lt_min d0 (by norm_num))
  have x1 : ε ≤ ε1 := by rw [hε]; exact min_le_left _ _
  have x2 : ε ≤ d := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have x3 : ε ≤ 1 / 16 := by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- the numbers ϰ, δ, K_0, γ
  obtain ⟨ka, k0, h⟩ := rat_small (start_all (s := fun i => (la0 i).2) hF.self_of_nhds h1 ε0)
  obtain ⟨δ, δ0, h⟩ := rat_small h
  obtain ⟨Kc, hK⟩ := eventually_atTop.1 h
  obtain ⟨n1, hn1⟩ := exists_nat_ge (max Kc 1)
  have h := hK (n1 : ℝ) ((le_max_left _ _).trans hn1)
  have K1 : (1 : ℝ) ≤ n1 := (le_max_right _ _).trans hn1
  have kr : (ka : ℝ) ≠ 0 := by exact_mod_cast k0.ne'
  have δr : (δ : ℝ) ≠ 0 := by exact_mod_cast δ0.ne'
  obtain ⟨_, SO0⟩ := h.exists
  have hs : ∀ i, 0 < (n1 : ℝ) + (la0 i).2 := fun i => (SO0.seg i).1
  obtain ⟨γ, γ0, SO, OC⟩ := rat_small (h.and (onecut_near (F := F) (la := la0) kr δr hF hs))
  obtain ⟨G1, hG1⟩ : ∃ G1, G1 = G0 (ka : ℝ) δ n1 γ inc (F fun i => (la0 i).1) la0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = BB (ka : ℝ) δ n1 (F fun i => (la0 i).1) la0 G1 := ⟨_, rfl⟩
  have SO : StartOK ε ka δ n1 γ inc (fun i => (la0 i).1) (fun i => (la0 i).2) (F fun i => (la0 i).1) b := by rw [hb, hG1]; exact SO
  -- the pins
  obtain ⟨n, x0, z0, s0, n2, nN, int, LI, P⟩ := pins_all SO hN
  have hZ : ∀ a, |LL (b a.1) (x0 a) (z0 a) (fun l => (s0 a l : ℝ)) - 1| < 1 / 16 := fun a =>
    hL _ _ _ _ (fun k => ((SO.close a.1).1 k).trans_le x1) (fun k => ((SO.close a.1).2 k).trans_le x1) ((P.cl a).1.trans_le x1) ((P.cl a).2.1.trans_le x1) fun l => ((P.cl a).2.2 l).trans_le x1
  have pn : ∀ a, PinNear ρ (z0 a) (LL (b a.1) (x0 a) (z0 a) fun l => (s0 a l : ℝ)) fun l => (s0 a l : ℝ) := fun a =>
    ⟨by rw [← hd]; exact (P.cl a).2.1.le.trans x2, (hZ a).le, fun l => ((P.cl a).2.2 l).le.trans x3⟩
  choose ξ i1 i2 i3 i4 i5 using fun a => xi_ex hR iR (pn a)
  refine ⟨H0, n, ka, δ, n1, γ, x0, z0, s0, ξ, k0, δ0, ?_, γ0, n2, nN, int, LI, ?_⟩
  · have : (1 : ℚ) ≤ n1 := by exact_mod_cast K1
    linarith
  let D0 : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)) := ⟨ka, δ, n1, 1, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩
  have ern : ∀ j i k, D0.rn j i (D0.ht b j) k = zr R (z0 j) (LL (b j.1) (x0 j) (z0 j) fun l => (s0 j l : ℝ)) (fun l => (s0 j l : ℝ)) (pX R (z0 j) (LL (b j.1) (x0 j) (z0 j) fun l => (s0 j l : ℝ)) (fun l => (s0 j l : ℝ)) fun k => (ξ j i k : ℝ)) k := fun j i k => by
    rcases k with _ | k
    · exact ((i5 j i).2).symm
    · exact ((i5 j i).1 k).symm
  have X : XiOK D0 ρ (D0.ht b) := ⟨i1, i2, fun j i k => by rw [ern]; exact i3 j i k, fun j i k i' k' e => i4 j i k i' k' (by rw [ern, ern] at e; exact e)⟩
  have hla' : (fun i => ((la0 i).1, (la0 i).2)) = la0 := rfl
  filter_upwards [win_start D0 n2 H3 HE x3 SO P hZ X] with K hK D hD
  obtain ⟨hf, k1, k2, W⟩ := hK
  have eD : D = D0.wK K := by rw [hD]; show _ = LD.mk _ _ _ _ _ _ _ _ _ _ _ _; simp [D0]
  subst eD
  refine ⟨hf, ?_⟩
  have cl : ContinuousAt (lamt B c) p0 := lamt_cont B hc.self_of_nhds hp
  have cl2 : ContinuousAt (fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => (lamt B c y.1, y.2)) (p0, G1) :=
    (ContinuousAt.comp (g := lamt B c) (f := fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => y.1) cl continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have cm : ContinuousAt (fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => fun i => (lamt B c y.1 i).1) (p0, G1) :=
    continuousAt_pi.2 fun i => continuous_fst.continuousAt.comp (f := fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => lamt B c y.1 i) (continuousAt_pi.1 (ContinuousAt.comp (g := lamt B c) (f := fun y : (I → E →L[ℝ] ℝ) × (I → FF r) => y.1) cl continuous_fst.continuousAt) i)
  unfold ContinuousAt at cl2 cm
  beta_reduce at cl2 cm
  dsimp only at cl2 cm
  rw [← hla] at cl2 cm
  have hZ2 : ∀ j, |LL (b j.1) (x0 j) (z0 j) fun l => (s0 j l : ℝ)| < 2 := fun j => by have := abs_lt.1 (hZ j); rw [abs_lt]; constructor <;> linarith
  have X2 : ∀ j i, ‖D0.par j i (LL (b j.1) (x0 j) (z0 j) fun l => (s0 j l : ℝ)) - PaperM.p0 ρ (z0 j) i‖ < 1 / 2 := fun j i => (i2 j i).trans (by norm_num)
  have a1 := cl2.eventually (win_open (D0.wK K) hf HE k1 k2 (la := la0) (G := G1) hFc.self_of_nhds hs (by rw [hb] at W; exact W) (fun j => by
      have := abs_lt.1 (P.cl j).1; show |(x0 j : ℝ)| ≤ 2; linarith) (fun j => (P.cl j).2.1.le.trans (x3.trans (by norm_num)))
    (fun j => by have h := hZ2 j; rw [hb] at h; exact h) fun j i => by have h := X2 j i; rw [hb] at h; exact h)
  have a2 := cl2.eventually (hG1 ▸ OC)
  have a3 := cm.eventually hF.eventually_nhds
  have a4 := cm.eventually hFc
  have a5 : ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G1), ∀ i, 0 < (n1 : ℝ) + (lamt B c y.1 i).2 := cl2.eventually (eventually_all.2 fun i =>
    (by fun_prop : Continuous fun x : (I → FV r × ℝ) × (I → FF r) => (n1 : ℝ) + (x.1 i).2).continuousAt.eventually (lt_mem_nhds (hs i)))
  have a6 : ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G1), ∀ i, 0 < y.1 i (B.symm (1, 0, 0)) := eventually_all.2 fun i =>
    (((ContinuousLinearMap.apply ℝ ℝ (B.symm (1, 0, 0))).continuous.comp ((continuous_apply i).comp continuous_fst)).continuousAt).eventually (lt_mem_nhds (hp i))
  have a7 : ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G1), ContinuousAt c y.1 := continuous_fst.continuousAt.eventually hc
  rw [show G0 (ka : ℝ) δ ((n1 : ℚ) : ℝ) γ inc (F fun i => (la0 i).1) la0 = G1 by rw [hG1]; push_cast; rfl]
  filter_upwards [a1, a2, a3, a4, a5, a6, a7] with y y1 y2 y3 y4 y5 y6 y7 hG
  refine ⟨y1, fun mat => ?_⟩
  refine st_thin B (D0.wK K) hf kr δr (fun a => ⟨(a, 0), rfl⟩) y7 y6 y3 y4 y5 hG y1 (fun ψ h0 hψ i k hi hk' => ?_) mat
  obtain ⟨l, _, _, _, _, _, l0, e, -⟩ := st_points (D0.wK K) (by show 1 ≤ n; omega) (by show 1 ≤ H0; omega) _ h0 fun k => hψ (.inl k)
  exact y2 hG ψ (by rw [e, LinearMap.smul_apply, ev_one]; simpa using l0) (fun ν => hψ (.inr (.inl ν))) i k hi hk'

/--
STATEMENT. Let p^0 be a list of forms and c(p) a function that is continuous near p^0, such that h^0 with p^0_i + c_i(p^0) h^0 is a star (the hypothesis of Theorem thm:host). Then there are H_0, rational ϰ, δ, K_0, γ > 0, a number n_*, d = r + 4 rational pins with independent vectors for each element of the list B, and rational rim numbers, such that for all large K there is a neighbourhood of the start values (p^0,G^0) with this property. If (p',G') is in it, G'(q_0) = 0, and the set of the independent subsets of x(λ~(p),G) is constant near (p',G') with G(q_0) = 0, then the pattern of x(λ,G') is constant for all λ near λ' = λ~(p').
SOURCE.
HAND PROOF. The coordinates give the parameter λ^1 (`Frame.coord`). The facts on the polytope Φ and the continuity of its vertices follow from the star (`vtx_poly`, by the `PT4.Dm.starVert`). The coefficient of p^0_i at c is positive, because the point c = 1, f = 0 is an inner point of Φ and h^0 is 0 there. Now all choices are made in the order of the paper, and the facts of the window hold near the start values (`win_start`, `win_open`). Then `st_thin` applies at each (p',G') near the start values.
FIDELITY. `IsStar` is the definition of a star (`isStar_dot`). `Frame B h^0 p` lists the choices of the paper for the coordinates; they exist for each star (`frame_ex`). `IsVtx` lists the vertices f_ν as functions of the m^i; they exist (`vtx_ex`). The continuity of c near p^0 is a hypothesis of Theorem thm:host. The rim rows R_k are those of the paper (`RimRows`, different numbers; they exist by `rim_ex`). N is any positive integer, for example 12 times the denominators of the R_k. `lamt B c p` is λ~(p), the parameter of (h^0; p + c(p) h^0). The rationality of the coordinates B is not used and not stated. The window facts (W1), (W2) and |x - x_0| < 1/n_* of (W4) are in the conclusion (`WinAt`). -/
theorem st_thin_star [Fintype V] [Fintype I] {ρ : ℝ} {R : RP r → ℝ} (hR : RimRows ρ R) (iR : Function.Injective R) {N : ℕ} (hN : 0 < N)
    {h0 : E →L[ℝ] ℝ} {c : (I → E →L[ℝ] ℝ) → I → ℝ} {p0 : I → E →L[ℝ] ℝ} (hc : ∀ᶠ p in 𝓝 p0, ContinuousAt c p)
    (S : IsStar (h0 : E →ₗ[ℝ] ℝ) fun i => ((p0 i + c p0 i • h0 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) (hB : Frame B h0 fun i => p0 i + c p0 i • h0)
    {F : (I → FV r) → V → FV r} (H : IsVtx (fun i => (lamt B c p0 i).1) F) :
    ∃ (H0 n : ℕ) (ka δ K0 γ : ℚ) (x0 z0 : (V ⊕ I) × Fin (r + 4) → ℚ) (s0 : (V ⊕ I) × Fin (r + 4) → Fin r → ℚ) (ξ : (V ⊕ I) × Fin (r + 4) → Fin (r + 2) → RP r → ℚ), 0 < ka ∧ 0 < δ ∧ 0 < K0 ∧ 0 < γ ∧ 2 ≤ n ∧ N ∣ n ∧ (∀ a, ∃ k : ℤ, (n : ℚ) * x0 a = N * k) ∧
      (∀ a, LinearIndependent ℝ fun t : Fin (r + 4) => pvec ((x0 (a, t) : ℝ), (z0 (a, t) : ℝ), fun l => (s0 (a, t) l : ℝ))) ∧
      ∀ᶠ K : ℝ in atTop, ∀ D : LD r (V ⊕ I) ((V ⊕ I) × Fin (r + 4)), D = ⟨ka, δ, K0, K, R, n, H0, Prod.fst, fun a => x0 a, fun a => z0 a, fun a l => s0 a l, fun a i k => ξ a i k⟩ → D.Fix ∧
        ∀ᶠ y : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 (p0, G0 ka δ K0 γ (onf (fun i => (lamt B c p0 i).1) (F fun i => (lamt B c p0 i).1)) (F fun i => (lamt B c p0 i).1) (lamt B c p0)), (∀ i, evq (y.2 i) = 0) →
          WinAt D (lamt B c y.1) (BB D.ka D.δ D.K0 (F fun i => (lamt B c y.1 i).1) (lamt B c y.1) y.2) ∧
          ((∀ᶠ x : (I → E →L[ℝ] ℝ) × (I → FF r) in 𝓝 y, (∀ i, evq (x.2 i) = 0) → ∀ S : Set (Kn D ⊕ (V ⊕ I)),
            LinearIndependent ℝ (fun u : S => xL D F (lamt B c x.1) x.2 u) ↔ LinearIndependent ℝ (fun u : S => xL D F (lamt B c y.1) y.2 u)) →
          ∀ᶠ la in 𝓝 (lamt B c y.1), SamePat (xL D F la y.2) (xL D F (lamt B c y.1) y.2)) := by
  have hz := hB.hz
  have Sc : StarCoord (fun i => (lamt B c p0 i).1) fun i => (lamt B c p0 i).2 := by
    have := hB.coord S; rw [hz] at this; exact this
  have P := vtx_poly Sc H
  refine st_thin_pins B hR iR hN hc (fun i => ?_) (P.mono fun _ h => h.1) (P.mono fun _ h => h.2) Sc.m1
  have h := hB.inn i
  have e : h0 (B.symm (1, 0, 0)) = 0 := by rw [hB.hB]; simp
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, e, smul_zero, add_zero] at h
  exact h

end last

end PaperM
