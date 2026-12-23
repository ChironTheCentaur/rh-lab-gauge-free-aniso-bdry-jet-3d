/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Gauge-Free Lee–Uhlmann Arbitrary-Order Boundary Jet Determination and Real-Analyticity of the Nonlinear Weak `H¹(Q_L)` 3D Anisotropic DtN Map

Six self-contained Mathlib-only theorems in the non-vacuous Hilbert Sobolev space `H¹(Q_L)` on
the 3D cube `Q_L = (-L/2, L/2]³`:

1. `analyticAt_and_concavity_weakDtN`: real-analyticity (`AnalyticAt`) at `t = 0` of the nonlinear
   weak `H¹(Q_L)` anisotropic DtN pairing `t ↦ ⟨Λ_{A₀ + t H} G, K⟩` for any bounded measurable
   uniformly elliptic `A₀` and bounded measurable symmetric perturbation `H`, together with
   universal diagonal concavity (`d²/dt² |_{t=0} ⟨Λ_{A₀ + t H} G, G⟩ ≤ 0`) and exact zero
   characterization.
2. `exists_orderN_bdryNormal_diffeo_3D`: for any smooth uniformly elliptic 3D anisotropic
   conductivity `A`, any open patch `B(x₀, δ) × {-L/2}` of the bottom face, and any finite order
   `N : ℕ`, existence of an explicit global `C^∞` boundary-fixing box diffeomorphism `(Φ, Ψ)` of
   `Q_L` putting `Φ_* A` into order-`N` boundary-normal gauge (both in adjugate and entry form).
3. `gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1`: gauge-free Lee–Uhlmann (1989, *CPAM*,
   Theorem 1.1) arbitrary-order boundary jet determination in weak `H¹(Q_L)` with zero
   boundary-normal-gauge input hypothesis — for every finite order `N`, constructs global `C^∞`
   boundary-fixing diffeomorphisms `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` into order-`(2 N + 5)` boundary-normal
   gauge whose normal derivatives of orders `0 ≤ m ≤ N` agree identically on `B(x₀, δ) × {-L/2}`.
4. `gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1`: single-relative-diffeomorphism form — for every
   finite order `N`, constructs a single global `C^∞` boundary-fixing diffeomorphism `(Φ, Ψ)` of
   `Q_L` such that `∂_z^m (Φ_* A₁) = ∂_z^m A₂` for all `0 ≤ m ≤ N` across `B(x₀, δ) × {-L/2}`.
5. `tiltedVaryingCond_witness`: non-vacuous `C^∞` `z`-varying anisotropic witness violating
   boundary-normal gauge at both order 0 and order 1, with order-`N` normal-gauge companions having
   equal weak `H¹(Q_2)` DtN map and strictly distinct boundary value.
6. `secondDeriv_weakDtN_strict_neg_witness`: non-vacuous strict concavity witness (`d²/dt² < 0`)
   for `A₀ = I₃`, `H(x) = x₀ · I₃`, `g(x) = x₀` on `Q_2`.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace GaugeFreeAnisoBdryJet3DChallenge
open MeasureTheory Filter Topology Metric Set Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

/-- Uniform symmetry and ellipticity `c_min |v|² ≤ vᵀ A(x) v ≤ C_max |v|²`. -/
def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ (x : Rd d), (A x).IsSymm ∧ ∀ (v : Fin d → ℝ),
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsMeasurableAnisoElliptic (L c_min C_max : ℝ) (A : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j) (μBox3 L)) ∧
  (∀ᵐ x ∂(μBox3 L), (A x).IsSymm ∧
    ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
      dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))

/-- Essentially bounded symmetric measurable matrix perturbation on `Q_L`. -/
def IsBddSymmPert (L M : ℝ) (H : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => H x i j) (μBox3 L)) ∧
  ∀ᵐ x ∂(μBox3 L), (H x).IsSymm ∧ ∀ i j : Fin 3, |H x i j| ≤ M

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

/-- Weak conormal `H¹(Q_L)` DtN equality (`Λ_{A₁} = Λ_{A₂}`) on all `C²` boundary data. -/
def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

open Classical in
/-- Total weak `H¹(Q_L)` DtN pairing `⟨Λ_A G, H⟩`: equals `∫_{Q_L} (∇U)ᵀ A (∇H) dx` for the unique
weak `A`-harmonic Dirichlet lift `U ∈ G + H¹₀(Q_L)` whenever a unique lift exists, and `0` else. -/
noncomputable def weakDtNVal (L : ℝ) (A : AnisoMatR 3) (G H : H1Ambient L) : ℝ :=
  if h : ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L then
    h1AnisoBilin L A h.choose H
  else 0

open Classical in
/-- Canonical `H¹(Q_L)` jet representative of a `C¹` function `u : R3 → ℝ`. -/
noncomputable def embJet (L : ℝ) (u : R3 → ℝ) : H1Ambient L :=
  if h : ∃ G : H1Ambient L, IsH1Jet L u G then h.choose else 0

/-- Matrix representation of a linear map `ℝ³ →L[ℝ] ℝ³` in the standard basis. -/
noncomputable def clmToMat (L : R3 →L[ℝ] R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => L (EuclideanSpace.single j 1) i

/-- Pointwise Tartar conductivity pushforward `|det J|⁻¹ · (J A Jᵀ)`. -/
noncomputable def pushforwardMatAt (J A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |J.det|⁻¹ • (J * A * Jᵀ)

/-- Tartar pushforward `(Φ_* A)(y) = |det DΦ(Ψ y)|⁻¹ DΦ(Ψ y) A(Ψ y) DΦ(Ψ y)ᵀ`. -/
noncomputable def boxDiffeoPush (Φ Ψ : R3 → R3) (A : AnisoMatR 3) (y : R3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  pushforwardMatAt (clmToMat (fderiv ℝ Φ (Ψ y))) (A (Ψ y))

/-- Iterated directional derivative `∂_{x_i}^n F` along the `i`-th standard basis vector. -/
noncomputable def iterDirDerivR (i : Fin 3) : ℕ → (R3 → ℝ) → (R3 → ℝ)
  | 0, F => F
  | n + 1, F => fun x => fderiv ℝ (iterDirDerivR i n F) x (b3 i)

/-- Global `C^∞` diffeomorphism `(Φ, Ψ)` of `ℝ³` preserving `Q_L`, fixing all six faces of `∂Q_L`
pointwise, with strictly positive Jacobian determinant everywhere and equal to `id` off a ball. -/
def IsGlobalBoxDiffeo (L : ℝ) (Φ Ψ : R3 → R3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Φ ∧
  ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
  (∀ x, Ψ (Φ x) = x) ∧
  (∀ x, Φ (Ψ x) = x) ∧
  (∀ x, Φ x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L) ∧
  (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
    Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y) ∧
  (∀ x, 0 < (fderiv ℝ Φ x).det) ∧
  (∃ R : ℝ, ∀ x, x ∉ Metric.closedBall (0 : R3) R → Φ x = x)

/-- Order-`N` boundary-normal gauge on `B(x₀, δ) × {-L/2}`: the adjugate metric `g = A.adjugate`
satisfies `∂_z^k g₀₂ = ∂_z^k g₁₂ = ∂_z^k (g₂₂ - 1) = 0` for all `0 ≤ k ≤ N`. -/
def IsOrderNBdryNormalGauge (L : ℝ) (x₀ : R2) (δ : ℝ) (N : ℕ) (A : AnisoMatR 3) : Prop :=
  ∀ x' ∈ Metric.ball x₀ δ, ∀ k ≤ N,
    iterDirDerivR 2 k (fun x => (A x).adjugate 0 2) (pt3 x' (-L / 2)) = 0 ∧
    iterDirDerivR 2 k (fun x => (A x).adjugate 1 2) (pt3 x' (-L / 2)) = 0 ∧
    iterDirDerivR 2 k (fun x => (A x).adjugate 2 2 - 1) (pt3 x' (-L / 2)) = 0

/-- Concrete constant tilted anisotropic matrix with `A₀₂ = A₁₂ = 1 ≠ 0` and `det A_T = 2 ≠ 1`. -/
def tiltedMat : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 1, 1; 1, 1, 3]

/-- Concrete smooth `z`-varying tilted conductivity violating boundary-normal gauge at both
order `0` and order `1` on `{x₂ = -1}`. -/
noncomputable def tiltedVaryingCond (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  tiltedMat + (Real.sin (x 2) / 16) • !![0, 0, 1; 0, 0, 0; 1, 0, 0]


/-- **Real-Analyticity and Concavity of the Nonlinear Weak `H¹(Q_L)` Anisotropic DtN Map:**
for any bounded measurable uniformly elliptic background `A₀`, any bounded measurable symmetric
perturbation `H`, and any `G, K ∈ H¹(Q_L)`, the DtN pairing `t ↦ ⟨Λ_{A₀ + t H} G, K⟩` is
real-analytic at `t = 0`, concave on the diagonal (`d²/dt² ≤ 0`), with vanishing 2nd derivative iff
`∫_{Q_L} (∇U_G)ᵀ H (∇E) dx = 0` for all `E ∈ H¹₀(Q_L)`. -/
theorem analyticAt_and_concavity_weakDtN {L c_min C_max M : ℝ} (hL : 0 < L)
    (hc : 0 < c_min) {A₀ H : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A₀) (hM : 0 ≤ M)
    (hH : IsBddSymmPert L M H) {G K : H1Ambient L}
    (hG : G ∈ H1Box3 L) (hK : K ∈ H1Box3 L) :
    AnalyticAt ℝ (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G K) 0 ∧
    iteratedDeriv 2 (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G G) 0 ≤ 0 ∧
    (iteratedDeriv 2 (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G G) 0 = 0 ↔
      ∀ U : H1Ambient L, IsWeakH1AnisoHarmonic L A₀ U → U - G ∈ H10Box3 L →
        ∀ E ∈ H10Box3 L, h1AnisoBilin L H U E = 0) := by
  sorry

/-- **Existence of Order-`N` Boundary-Normal Coordinates via Global `C^∞` Box Diffeomorphisms:**
for any smooth uniformly elliptic 3D conductivity `A`, open patch `B(x₀, δ) ⊂ (-L/2, L/2)²`, and
finite order `N : ℕ`, there exists a global `C^∞` boundary-fixing box diffeomorphism `(Φ, Ψ)` such
that `Φ_* A` satisfies `IsOrderNBdryNormalGauge L x₀ δ N` (equivalently `∂_z^k (Φ_* A)₀₂ = 0`,
`∂_z^k (Φ_* A)₁₂ = 0`, and `∂_z^k (det (Φ_* A)_T - 1) = 0` for all `k ≤ N` on `B(x₀, δ)`). -/
theorem exists_orderN_bdryNormal_diffeo_3D {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (N : ℕ) :
    ∃ Φ Ψ : R3 → R3,
      IsGlobalBoxDiffeo L Φ Ψ ∧
      IsOrderNBdryNormalGauge L x₀ δ N (boxDiffeoPush Φ Ψ A) ∧
      ∀ x' ∈ Metric.ball x₀ δ, ∀ k ≤ N,
        iterDirDerivR 2 k (fun x => boxDiffeoPush Φ Ψ A x 0 2) (pt3 x' (-L / 2)) = 0 ∧
        iterDirDerivR 2 k (fun x => boxDiffeoPush Φ Ψ A x 1 2) (pt3 x' (-L / 2)) = 0 ∧
        iterDirDerivR 2 k (fun x => boxDiffeoPush Φ Ψ A x 0 0 * boxDiffeoPush Φ Ψ A x 1 1 -
          boxDiffeoPush Φ Ψ A x 0 1 ^ 2 - 1) (pt3 x' (-L / 2)) = 0 := by
  sorry

/-- **Gauge-Free Lee–Uhlmann (1989, *CPAM*, Theorem 1.1) Boundary Jet Determination in Weak
`H¹(Q_L)` (Canonical Normal-Gauge Form):**
for any two smooth uniformly elliptic 3D anisotropic conductivities `A₁, A₂` with equal weak
`H¹(Q_L)` DtN maps (zero boundary-normal-gauge input hypothesis) and any finite order `N : ℕ`,
there exist global `C^∞` boundary-fixing box diffeomorphisms `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` into
order-`(2 N + 5)` boundary-normal gauge whose normal derivatives of orders `0 ≤ m ≤ N` agree
identically across `B(x₀, δ) × {-L/2}`. -/
theorem gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) (N : ℕ) :
    ∃ Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3,
      IsGlobalBoxDiffeo L Φ₁ Ψ₁ ∧ IsGlobalBoxDiffeo L Φ₂ Ψ₂ ∧
      IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) (boxDiffeoPush Φ₁ Ψ₁ A₁) ∧
      IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) (boxDiffeoPush Φ₂ Ψ₂ A₂) ∧
      ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
        iterDirDerivR 2 m (fun x => boxDiffeoPush Φ₁ Ψ₁ A₁ x i j) (pt3 x' (-L / 2)) =
          iterDirDerivR 2 m (fun x => boxDiffeoPush Φ₂ Ψ₂ A₂ x i j) (pt3 x' (-L / 2)) := by
  sorry

/-- **Gauge-Free Lee–Uhlmann Boundary Jet Determination (Single Relative Diffeomorphism Form):**
under the same hypotheses, for every finite order `N : ℕ`, there exists a single global `C^∞`
boundary-fixing box diffeomorphism `(Φ, Ψ)` of `Q_L` such that `Φ_* A₁` and `A₂` have identical
normal derivatives of orders `0 ≤ m ≤ N` across `B(x₀, δ) × {-L/2}`. -/
theorem gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) (N : ℕ) :
    ∃ Φ Ψ : R3 → R3,
      IsGlobalBoxDiffeo L Φ Ψ ∧
      ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
        iterDirDerivR 2 m (fun x => boxDiffeoPush Φ Ψ A₁ x i j) (pt3 x' (-L / 2)) =
          iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2)) := by
  sorry

/-- **Non-Vacuous `z`-Varying Tilted Anisotropic Witness:**
`tiltedVaryingCond` is `C^∞`, uniformly elliptic (`1/8 ≤ · ≤ 7`), violates boundary-normal gauge at
both order 0 and order 1 on `{x₂ = -1}`, and for every `N : ℕ` admits a global `C^∞`
boundary-fixing diffeomorphism companion `Φ_* tiltedVaryingCond` in `IsOrderNBdryNormalGauge 2 0 (1/2) N`
with identical weak `H¹(Q_2)` DtN map and strictly distinct boundary value at `(0, 0, -1)`. -/
theorem tiltedVaryingCond_witness :
    (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => tiltedVaryingCond x i j)) ∧
    IsAnisoElliptic (1 / 8) 7 tiltedVaryingCond ∧
    tiltedVaryingCond (pt3 0 (-1)) 0 2 ≠ 0 ∧
    tiltedVaryingCond (pt3 0 (-1)) 1 2 ≠ 0 ∧
    tiltedVaryingCond (pt3 0 (-1)) 0 0 * tiltedVaryingCond (pt3 0 (-1)) 1 1 -
      tiltedVaryingCond (pt3 0 (-1)) 0 1 ^ 2 ≠ 1 ∧
    iterDirDerivR 2 1 (fun x => tiltedVaryingCond x 0 2) (pt3 0 (-1)) ≠ 0 ∧
    (∀ N : ℕ, ∃ (c' C' : ℝ) (_ : 0 < c') (Φ Ψ : R3 → R3),
      IsGlobalBoxDiffeo 2 Φ Ψ ∧
      IsAnisoElliptic c' C' (boxDiffeoPush Φ Ψ tiltedVaryingCond) ∧
      IsAnisoElliptic c' C' tiltedVaryingCond ∧
      IsOrderNBdryNormalGauge 2 0 (1 / 2) N (boxDiffeoPush Φ Ψ tiltedVaryingCond) ∧
      HasEqualWeakH1AnisoDtN 2 (boxDiffeoPush Φ Ψ tiltedVaryingCond) tiltedVaryingCond ∧
      boxDiffeoPush Φ Ψ tiltedVaryingCond (pt3 0 (-1)) ≠ tiltedVaryingCond (pt3 0 (-1))) := by
  sorry

/-- **Strict Concavity Witness for the Nonlinear Weak `H¹(Q_2)` DtN Energy:**
for `L = 2`, `A₀ = I₃`, `H(x) = x₀ · I₃`, and affine Dirichlet trace `g(x) = x₀`, the DtN energy
`t ↦ ⟨Λ_{I₃ + t H} g, g⟩` is real-analytic at `t = 0` with strictly negative 2nd derivative. -/
theorem secondDeriv_weakDtN_strict_neg_witness :
    let A₀ : AnisoMatR 3 := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let H : AnisoMatR 3 := fun x => (x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let G : H1Ambient 2 := embJet 2 (fun x => x 0)
    IsMeasurableAnisoElliptic 2 1 1 A₀ ∧
    IsBddSymmPert 2 1 H ∧
    AnalyticAt ℝ (fun t : ℝ => weakDtNVal 2 (fun x => A₀ x + t • H x) G G) 0 ∧
    iteratedDeriv 2 (fun t : ℝ => weakDtNVal 2 (fun x => A₀ x + t • H x) G G) 0 < 0 := by
  sorry

end GaugeFreeAnisoBdryJet3DChallenge
end
