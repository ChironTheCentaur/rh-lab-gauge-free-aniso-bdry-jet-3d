/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Gauge-Free Lee–Uhlmann Arbitrary-Order Boundary Jet Determination, Nonlinear Weak `H¹` Anisotropic DtN Real-Analyticity, and Sharafutdinov Linearized Tensor Tomography

Eight self-contained Mathlib-only theorems in the non-vacuous Hilbert Sobolev space `H¹(Q_L)` on
the 3D cube `Q_L = (-L/2, L/2]³`:
1. `analyticAt_and_concavity_weakDtN`: Born–Neumann real-analyticity and universal diagonal concavity
   with exact zero criterion of `t ↦ ⟨Λ_{A₀ + t H} G, K⟩`.
2. `exists_orderN_bdryNormal_diffeo_3D`: explicit global `C^∞` boundary-fixing box diffeomorphism
   putting any smooth uniformly elliptic 3D conductivity into order-`N` boundary-normal coordinates.
3. `gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1`: gauge-free Lee–Uhlmann (1989, *CPAM*,
   Theorem 1.1) finite-order boundary jet determination in canonical order-`(2N + 5)` normal gauge.
4. `gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1`: single-relative-diffeomorphism boundary jet
   determination `∂_z^m (Φ_* A₁) = ∂_z^m A₂` for `0 ≤ m ≤ N` across `B(x₀, δ) × {-L/2}`.
5. `nonlinear_aniso_dtn_first_order_gauge_and_solenoidal_recon_3D_H1`: nonlinear-to-Sharafutdinov
   bridge at `A₀ = I₃` (infinitesimal diffeomorphism gauge, Saint-Venant vanishing, solenoidal `L²`
   uniqueness, and closed-form 3-probe reconstruction from `t`-derivatives of `weakDtNValC`).
6. `gauge_free_holder_aniso_bdry_cofactor_and_metric_3D_H1`: gauge-free `C^{0,α}` Hölder boundary
   cofactor and tangential metric `(det A) A⁻¹` reconstruction/uniqueness at any bottom-face point
   with zero normalizations, plus sharpness non-uniqueness of full boundary values `A(p₀)`.
7. `tiltedVaryingCond_witness`: `C^∞` `z`-varying tilted witness violating boundary-normal gauge at
   orders 0 and 1 with order-`N` normal-gauge companions having equal weak `H¹` DtN map.
8. `secondDeriv_weakDtN_strict_neg_witness`: strict concavity witness (`d²/dt² < 0`) on `Q_2`.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace GaugeFreeAnisoBdryJet3DChallenge
open MeasureTheory Filter Topology Metric Set Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix FourierTransform

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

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
def IsBddSymmPert (L M : ℝ) (H : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => H x i j) (μBox3 L)) ∧
  ∀ᵐ x ∂(μBox3 L), (H x).IsSymm ∧ ∀ i j : Fin 3, |H x i j| ≤ M
def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0
def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

open Classical in
noncomputable def weakDtNVal (L : ℝ) (A : AnisoMatR 3) (G H : H1Ambient L) : ℝ :=
  if h : ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L then
    h1AnisoBilin L A h.choose H
  else 0
open Classical in
noncomputable def embJet (L : ℝ) (u : R3 → ℝ) : H1Ambient L :=
  if h : ∃ G : H1Ambient L, IsH1Jet L u G then h.choose else 0
noncomputable def weakDtNValC (L : ℝ) (A : AnisoMatR 3) (u v : R3 → ℂ) : ℂ :=
  let g₁ := embJet L (fun x => (u x).re); let g₂ := embJet L (fun x => (u x).im)
  let h₁ := embJet L (fun x => (v x).re); let h₂ := embJet L (fun x => (v x).im)
  ((weakDtNVal L A g₁ h₁ - weakDtNVal L A g₂ h₂ : ℝ) : ℂ) +
    Complex.I * ((weakDtNVal L A g₁ h₂ + weakDtNVal L A g₂ h₁ : ℝ) : ℂ)
def DtNFirstOrderVanishes (L : ℝ) (H : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    HasDerivAt (fun t : ℝ => weakDtNVal L (fun x => 1 + t • H x) (embJet L g) (embJet L h)) 0 0

abbrev SymTensor (m d : ℕ) := Rd d → (Fin m → Fin d) → ℂ
def matToTensor (H : AnisoMatR 3) : SymTensor 2 3 :=
  fun x idx => ((H x (idx 0) (idx 1) : ℝ) : ℂ)
def tensorMap {m d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (T : (Fin m → Fin d) → ℂ)
    (idx : Fin m → Fin d) : ℂ :=
  ∑ j : Fin m → Fin d, T j * ∏ k : Fin m, A (idx k) (j k)
def projPerpMat {d : ℕ} (ξ : Rd d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => (if i = j then 1 else 0) - ((‖ξ‖⁻¹ * ξ i : ℝ) : ℂ) * ((‖ξ‖⁻¹ * ξ j : ℝ) : ℂ)
def solProjM (m : ℕ) {d : ℕ} (ξ : Rd d) (T : (Fin m → Fin d) → ℂ) : (Fin m → Fin d) → ℂ :=
  tensorMap (projPerpMat ξ) T
def crossMat3C (ξ : R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(ξ 2 : ℂ), (ξ 1 : ℂ); (ξ 2 : ℂ), 0, -(ξ 0 : ℂ); -(ξ 1 : ℂ), (ξ 0 : ℂ), 0]
def saintVenantM (m : ℕ) (ξ : R3) (T : (Fin m → Fin 3) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (crossMat3C ξ) T
def frameMat (b : OrthonormalBasis (Fin 3) ℝ R3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a i => (b a i : ℂ)
def countOnes {m : ℕ} (idx : Fin m → Fin 3) : ℕ :=
  (Finset.univ.filter (fun k : Fin m => idx k = 1)).card
def lagrangeWeight (m : ℕ) (k r : Fin (m + 1)) : ℂ :=
  ((m.choose k.1 : ℂ)⁻¹) * ((Real.sqrt (1 + (r : ℝ) ^ 2) : ℂ) ^ m) *
    (Lagrange.basis (Finset.univ : Finset (Fin (m + 1))) (fun j : Fin (m + 1) => (j : ℂ)) r).coeff k.1
def sharafutdinovReconFrame (m : ℕ) (vals : Fin (m + 1) → ℂ) (idx : Fin m → Fin 3) : ℂ :=
  if ∀ i : Fin m, idx i ≠ 2 then
    ∑ r : Fin (m + 1),
      lagrangeWeight m ⟨countOnes idx, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ r *
        vals r
  else 0
def sharafutdinovRecon3D (m : ℕ) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (vals : Fin (m + 1) → ℂ) : (Fin m → Fin 3) → ℂ :=
  tensorMap (frameMat b)ᴴ (sharafutdinovReconFrame m vals)
def tensorTrace3 (T : (Fin 2 → Fin 3) → ℂ) : ℂ := ∑ k : Fin 3, T ![k, k]
def traceRev3 (T : (Fin 2 → Fin 3) → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (if idx 0 = idx 1 then tensorTrace3 T else 0) - T idx
def fourierAnisoGauge (ξ : R3) (w : Fin 3 → ℂ) (idx : Fin 2 → Fin 3) : ℂ :=
  (ξ (idx 0) : ℂ) * w (idx 1) + (ξ (idx 1) : ℂ) * w (idx 0) -
    if idx 0 = idx 1 then ∑ k : Fin 3, (ξ k : ℂ) * w k else 0
def cgoHarmWave1 (ξ η : R3) (x : R3) : ℂ :=
  Complex.exp (-Complex.I *
    (((⟪Real.pi • ξ, x⟫ : ℝ) : ℂ) + Complex.I * ((⟪(Real.pi * ‖ξ‖) • η, x⟫ : ℝ) : ℂ)))
def cgoHarmWave2 (ξ η : R3) (x : R3) : ℂ :=
  Complex.exp (-Complex.I *
    (((⟪Real.pi • ξ, x⟫ : ℝ) : ℂ) + Complex.I * ((⟪(-(Real.pi * ‖ξ‖)) • η, x⟫ : ℝ) : ℂ)))
def probeOrthDir (b : OrthonormalBasis (Fin 3) ℝ R3) (r : Fin 3) : R3 :=
  (1 / Real.sqrt (1 + (r : ℝ) ^ 2)) • (-(r : ℝ) • b 0 + b 1)

def bdryCofactorMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 2 2 * M 0 0 - M 0 2 ^ 2, M 2 2 * M 0 1 - M 0 2 * M 1 2;
     M 2 2 * M 0 1 - M 0 2 * M 1 2, M 2 2 * M 1 1 - M 1 2 ^ 2]
def bdryCofactor2 (A : AnisoMatR 3) (p : R3) : Matrix (Fin 2) (Fin 2) ℝ := bdryCofactorMat (A p)
def bdryCofactorQuad (A : AnisoMatR 3) (p : R3) (ξ : R2) : ℝ :=
  bdryCofactor2 A p 0 0 * ξ 0 ^ 2 + 2 * bdryCofactor2 A p 0 1 * (ξ 0 * ξ 1) +
    bdryCofactor2 A p 1 1 * ξ 1 ^ 2
noncomputable def metricOfCond3D (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A.det • A⁻¹
def IsHolderAtOnBox (L : ℝ) (p : R3) (α : ℝ) (f : R3 → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ boxSetND b3 L, |f x - f p| ≤ C * ‖x - p‖ ^ α
noncomputable def polyMollifier1D (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 else 0
noncomputable def smoothstep7 (v : ℝ) : ℝ :=
  if v ≤ 0 then 1 else if v < 1 then 1 - 35 * v ^ 4 + 84 * v ^ 5 - 70 * v ^ 6 + 20 * v ^ 7 else 0
noncomputable def roughTanBump (x₀ : R2) (s : ℝ) (x : R3) : ℝ :=
  polyMollifier1D ((x 0 - x₀ 0) / s) * polyMollifier1D ((x 1 - x₀ 1) / s)
noncomputable def roughNormCut (L r₀ : ℝ) (x : R3) : ℝ := smoothstep7 (2 * (x 2 + L / 2) / r₀ - 1)
noncomputable def roughWkbCosBdry (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) (x : R3) : ℝ :=
  roughTanBump x₀ s x * roughNormCut L r₀ x *
    Real.cos ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)
noncomputable def roughWkbSinBdry (L r₀ : ℝ) (x₀ ξ : R2) (s : ℝ) (x : R3) : ℝ :=
  roughTanBump x₀ s x * roughNormCut L r₀ x *
    Real.sin ((ξ 0 * (x 0 - x₀ 0) + ξ 1 * (x 1 - x₀ 1)) / s ^ 2)
noncomputable def roughTanMass : ℝ := (350 / 429 : ℝ) ^ 2
noncomputable def bdryProbeEnergy (L : ℝ) (A : AnisoMatR 3) (x₀ ξ : R2) (s : ℝ) : ℝ :=
  weakDtNVal L A (embJet L (roughWkbCosBdry L (L / 2) x₀ ξ s))
      (embJet L (roughWkbCosBdry L (L / 2) x₀ ξ s)) +
    weakDtNVal L A (embJet L (roughWkbSinBdry L (L / 2) x₀ ξ s))
      (embJet L (roughWkbSinBdry L (L / 2) x₀ ξ s))

noncomputable def clmToMat (L : R3 →L[ℝ] R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => L (EuclideanSpace.single j 1) i
noncomputable def pushforwardMatAt (J A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |J.det|⁻¹ • (J * A * Jᵀ)
noncomputable def boxDiffeoPush (Φ Ψ : R3 → R3) (A : AnisoMatR 3) (y : R3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  pushforwardMatAt (clmToMat (fderiv ℝ Φ (Ψ y))) (A (Ψ y))
noncomputable def iterDirDerivR (i : Fin 3) : ℕ → (R3 → ℝ) → (R3 → ℝ)
  | 0, F => F
  | n + 1, F => fun x => fderiv ℝ (iterDirDerivR i n F) x (b3 i)

def IsGlobalBoxDiffeo (L : ℝ) (Φ Ψ : R3 → R3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Φ ∧ ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
  (∀ x, Ψ (Φ x) = x) ∧ (∀ x, Φ (Ψ x) = x) ∧
  (∀ x, Φ x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L) ∧
  (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
    Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y) ∧
  (∀ x, 0 < (fderiv ℝ Φ x).det) ∧
  (∃ R : ℝ, ∀ x, x ∉ Metric.closedBall (0 : R3) R → Φ x = x)

def IsOrderNBdryNormalGauge (L : ℝ) (x₀ : R2) (δ : ℝ) (N : ℕ) (A : AnisoMatR 3) : Prop :=
  ∀ x' ∈ Metric.ball x₀ δ, ∀ k ≤ N,
    iterDirDerivR 2 k (fun x => (A x).adjugate 0 2) (pt3 x' (-L / 2)) = 0 ∧
    iterDirDerivR 2 k (fun x => (A x).adjugate 1 2) (pt3 x' (-L / 2)) = 0 ∧
    iterDirDerivR 2 k (fun x => (A x).adjugate 2 2 - 1) (pt3 x' (-L / 2)) = 0

def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
def proj2 (x : R3) : R2 := x 0 • e2 0 + x 1 • e2 1
def IsBdryNormalGauge (S : Set R3) (A : AnisoMatR 3) : Prop :=
  ∀ x ∈ S, A x 0 2 = 0 ∧ A x 1 2 = 0 ∧ A x 2 0 = 0 ∧ A x 2 1 = 0 ∧
    A x 0 0 * A x 1 1 - A x 0 1 ^ 2 = 1
def SupportedOnBottomPatch (L : ℝ) (x₀ : R2) (δ : ℝ) (g : R3 → ℝ) : Prop :=
  (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    g (boxPoint b3 j (L / 2) y) = 0 ∧ (j ≠ 2 → g (boxPoint b3 j (-L / 2) y) = 0)) ∧
  ∀ (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    proj2 (boxPoint b3 2 (-L / 2) y) ∉ Metric.ball x₀ δ → g (boxPoint b3 2 (-L / 2) y) = 0
def HasEqualWeakH1LocalPatchAnisoDtN (L : ℝ) (x₀ : R2) (δ : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    SupportedOnBottomPatch L x₀ δ g → SupportedOnBottomPatch L x₀ δ h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

def tiltedMat : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 1, 1; 1, 1, 3]
noncomputable def tiltedVaryingCond (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  tiltedMat + (Real.sin (x 2) / 16) • !![0, 0, 1; 0, 0, 0; 1, 0, 0]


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

theorem nonlinear_aniso_dtn_first_order_gauge_and_solenoidal_recon_3D_H1 {L M : ℝ} (hL : 0 < L)
    (hM : 0 ≤ M) {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (hsym : ∀ x, (H x).IsSymm)
    (hsupp : ∀ x, x ∉ boxSetND b3 L → H x = 0) :
    (DtNFirstOrderVanishes L H →
      (∀ {ξ : R3}, ξ ≠ 0 →
        solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
        saintVenantM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) = 0 ∧
        ∃ w : Fin 3 → ℂ, (fun idx => 𝓕 (fun x => matToTensor H x idx) ξ) = fourierAnisoGauge ξ w) ∧
      ((∀ ξ : R3, ξ ≠ 0 →
        solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) =
          fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ) →
        H =ᵐ[volume] 0)) ∧
    (∀ {ξ : R3}, ξ ≠ 0 → ∀ (b : OrthonormalBasis (Fin 3) ℝ R3),
      b 2 = (‖ξ‖⁻¹ : ℝ) • ξ →
      sharafutdinovRecon3D 2 b (fun r : Fin 3 =>
          (-(((Real.pi : ℂ) ^ 2) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))⁻¹ *
            deriv (fun t : ℝ => weakDtNValC L (fun x => 1 + t • H x)
              (cgoHarmWave2 ξ (probeOrthDir b r))
              (cgoHarmWave1 ξ (probeOrthDir b r))) 0) =
        solProjM 2 ξ (fun idx => 𝓕 (fun x => traceRev3 (matToTensor H x) idx) ξ)) := by
  sorry

theorem gauge_free_holder_aniso_bdry_cofactor_and_metric_3D_H1 {L c C α : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hhol₁ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₁ x i j))
    (hhol₂ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x₀ (-L / 2)) α (fun x => A₂ x i j)) :
    (∀ {ξ : R2}, ξ ≠ 0 →
      Tendsto (bdryProbeEnergy L A₁ x₀ ξ) (𝓝[>] 0)
        (𝓝 (roughTanMass * Real.sqrt (bdryCofactorQuad A₁ (pt3 x₀ (-L / 2)) ξ)))) ∧
    (HasEqualWeakH1AnisoDtN L A₁ A₂ →
      bdryCofactor2 A₁ (pt3 x₀ (-L / 2)) = bdryCofactor2 A₂ (pt3 x₀ (-L / 2)) ∧
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 0 0 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 0 0 ∧
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 0 1 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 0 1 ∧
      metricOfCond3D (A₁ (pt3 x₀ (-L / 2))) 1 1 = metricOfCond3D (A₂ (pt3 x₀ (-L / 2))) 1 1) ∧
    (∃ (c' C' : ℝ) (_ : 0 < c') (B : AnisoMatR 3),
      (∀ i j : Fin 3, Continuous (fun x => B x i j)) ∧
      IsAnisoElliptic c' C' B ∧ IsAnisoElliptic c' C' A₁ ∧
      HasEqualWeakH1AnisoDtN L B A₁ ∧
      B (pt3 x₀ (-L / 2)) ≠ A₁ (pt3 x₀ (-L / 2)) ∧
      bdryCofactor2 B (pt3 x₀ (-L / 2)) = bdryCofactor2 A₁ (pt3 x₀ (-L / 2))) := by
  sorry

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

theorem secondDeriv_weakDtN_strict_neg_witness :
    let A₀ : AnisoMatR 3 := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let H : AnisoMatR 3 := fun x => (x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let G : H1Ambient 2 := embJet 2 (fun x => x 0)
    IsMeasurableAnisoElliptic 2 1 1 A₀ ∧
    IsBddSymmPert 2 1 H ∧
    AnalyticAt ℝ (fun t : ℝ => weakDtNVal 2 (fun x => A₀ x + t • H x) G G) 0 ∧
    iteratedDeriv 2 (fun t : ℝ => weakDtNVal 2 (fun x => A₀ x + t • H x) G G) 0 < 0 := by
  sorry


theorem local_patch_gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN L x₀ δ A₁ A₂) (N : ℕ) :
    ∃ Φ Ψ : R3 → R3,
      IsGlobalBoxDiffeo L Φ Ψ ∧
      ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
        iterDirDerivR 2 m (fun x => boxDiffeoPush Φ Ψ A₁ x i j) (pt3 x' (-L / 2)) =
          iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2)) := by
  sorry

theorem local_patch_real_analytic_aniso_calderon_3D_H1 {L c_min C_max r_g δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g) (hδ : 0 < δ)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN L x₀ δ A₁ A₂) :
    ((∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁ x i j) U) →
      (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂ x i j) U) →
      IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁ →
      IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂ →
      ∀ x ∈ U, A₁ x = A₂ x) ∧
    (∀ {Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3},
      IsGlobalBoxDiffeo L Φ₁ Ψ₁ → IsGlobalBoxDiffeo L Φ₂ Ψ₂ →
      (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => boxDiffeoPush Φ₁ Ψ₁ A₁ x i j) U) →
      (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => boxDiffeoPush Φ₂ Ψ₂ A₂ x i j) U) →
      IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) (boxDiffeoPush Φ₁ Ψ₁ A₁) →
      IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) (boxDiffeoPush Φ₂ Ψ₂ A₂) →
      ∀ x ∈ U, boxDiffeoPush Φ₁ Ψ₁ A₁ x = boxDiffeoPush Φ₂ Ψ₂ A₂ x) := by
  sorry

theorem local_patch_probe_and_cofactor_3D_H1 :
    (let g := roughWkbCosBdry 2 1 (0 : R2) (WithLp.toLp 2 ![(1 : ℝ), 0]) (1 / 8);
      ContDiff ℝ 2 g ∧ SupportedOnBottomPatch 2 (0 : R2) (1 / 4) g ∧
      g (pt3 (0 : R2) (-1)) = 1225 / 1024) ∧
    (∀ {L c C α δ : ℝ}, 0 < L → 0 < c → 0 < α → α ≤ 1 →
      ∀ {x₀ x' : R2}, x' ∈ Metric.ball x₀ δ → |x' 0| < L / 2 → |x' 1| < L / 2 →
      ∀ {A₁ A₂ : AnisoMatR 3},
        (∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) →
        (∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) →
        IsAnisoElliptic c C A₁ → IsAnisoElliptic c C A₂ →
        (∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x' (-L / 2)) α (fun x => A₁ x i j)) →
        (∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x' (-L / 2)) α (fun x => A₂ x i j)) →
        HasEqualWeakH1LocalPatchAnisoDtN L x₀ δ A₁ A₂ →
        bdryCofactor2 A₁ (pt3 x' (-L / 2)) = bdryCofactor2 A₂ (pt3 x' (-L / 2))) := by
  sorry

end GaugeFreeAnisoBdryJet3DChallenge
end
